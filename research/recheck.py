"""Optional local compilation cache. Audit and replay the entire closure every time.

Trust the local workspace and its earlier builds. Only accept retained modules
from completed --keep runs at the same source, kernel and mathlib revisions.
The default (no --reuse) remains a clean run of proofs/proofs.py.
"""
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import shutil
import subprocess
import sys

from verify import HERE, PIN, closure, digest


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def retained(local, out, version, frozen):
    selected = set()
    origins = []
    for file in sorted((HERE/'build').glob('*/compiled.json'), reverse=True):
        info = json.loads(file.read_text())
        modules = sorted(info['modules'])
        wanted = (set(modules) & local) - selected
        if not wanted:
            continue
        if digest(modules) != info['sources'] or closure(modules)[0] != modules:
            continue
        audit = (file.parent/'audit.log').read_text().splitlines()
        check = (file.parent/'replay.log').read_text().splitlines()
        if audit[:2] != [version, 'mathlib '+PIN]:
            continue
        if not audit[-1].startswith('AUDIT modules='+str(len(modules))+' '):
            continue
        if check[-1] != 'KERNEL '+audit[-1][6:]:
            continue
        if sorted(z[7:] for z in check if z.startswith('REPLAY ')) != modules:
            continue
        origins.append((info['sources'], len(wanted)))
        for name in sorted(wanted):
            src = 'formal/'+name+'.lean'
            require((frozen/src).read_bytes() == (HERE/'proofs'/src).read_bytes(), name+' changed')
            obj = name+'.olean'
            shutil.copyfile(file.parent/'olean'/obj, out/obj)
            expected = info['modules'][name]
            require(sha256((out/obj).read_bytes()).hexdigest() == expected, 'Artifact mismatch '+name)
        selected.update(wanted)
        if selected == local:
            break
    return selected, origins


def lean(*args):
    r = subprocess.run(['lean','--trust=0','-DwarningAsError=true','-j2',*args],text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if r.returncode or re.search(r'error:|warning:|sorryAx|panic!|PANIC|uncaught exception',r.stdout):
        raise RuntimeError(r.stdout)
    return r.stdout


def main():
    require(__debug__, 'Use Python without -O')
    root, out = Path(os.environ['root']), Path(os.environ['out'])
    log = Path(sys.argv[1])
    require(not any(out.iterdir()), 'Output directory must be empty')
    version = subprocess.check_output(['lean','--version'],text=True).strip()
    require('version 4.19.0,' in version, version)
    rev = subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()
    require(rev == PIN, rev)

    src = {p.stem:p.read_text() for p in sorted((root/'formal').glob('*.lean'))}
    graph = {m:set(re.findall(r'^import (\S+)$', s, re.M)) for m,s in src.items()}
    external = set.union(*graph.values()) - set(graph)
    require(all(t.startswith('Mathlib.') for t in external), 'Unexpected imports')
    anchors = []
    for name,s in src.items():
        if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|partial|implemented_by)\b',s):
            raise RuntimeError(name+' contains a prohibited declaration')
        expected = re.findall(r'^(?:theorem|lemma) (\S+)',s,re.M)
        items = re.findall(r'^#print axioms (\S+)',s,re.M)
        require(items and sorted(expected)==sorted(t.split('.')[-1] for t in items), name)
        anchors.extend(items)
    require(len(anchors)==len(set(anchors)), 'Duplicate source anchor')
    kept, sources = retained(set(src), out, version, root)
    print('Reused',len(kept),'of',len(src),'modules',flush=True)
    (log/'reuse.json').write_text(json.dumps(sources,indent=2)+'\n')

    def compile_one(m):
        return lean('-R',root/'formal','-o',out/(m+'.olean'),root/'formal'/(m+'.lean'))

    order = TopologicalSorter({m:sorted(deps-external) for m,deps in graph.items()})
    order.prepare()
    names = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        while order.is_active():
            layer = sorted(order.get_ready())
            fresh = [m for m in layer if m not in kept]
            if fresh:
                list(pool.map(compile_one, fresh))
                print('built',*fresh,flush=True)
            names.extend(layer)
            order.done(*layer)
    require(sorted(p.stem for p in out.glob('*.olean'))==sorted(names), 'Incomplete module set')

    def array(values):
        return '#['+','.join(chr(96)+m for m in values)+']'

    imports = 'import Lean\n'+''.join('import '+m+'\n' for m in names)
    probe = out/'Names.lean'
    probe.write_text(imports+''.join('#print axioms '+t+'\n' for t in anchors))
    review = out/'Audit.lean'
    review.write_text(imports+'def auditedModules : Array Lean.Name := '+array(names)+'\n'+
                      'def declarations : Array Lean.Name := '+array(anchors)+'\n'+
                      (root/'Audit.lean.in').read_text())
    with ThreadPoolExecutor(max_workers=2) as pool:
        kernel = pool.submit(lean,'--run',root/'Replay.lean',*names,*sorted(external))
        axioms = lean(probe)
        require(all(f"'{t}' depends on axioms:" in axioms or f"'{t}' does not depend" in axioms
                    for t in anchors), 'Missing source declaration')
        (log/'axioms.log').write_text(axioms)
        stats,_,signatures = lean(review).partition('THEOREM TYPES\n')
        replay = kernel.result()
    require(signatures and 'AXIOMS #[' in stats, 'Missing signatures or axiom list')
    require(sorted(re.findall(r'^REPLAY (\S+)$',replay,re.M)) == sorted(names), 'Replay gaps')
    checked = re.findall(r'^AUDIT (.+)$',stats,re.M)
    require(len(checked)==1 and checked==re.findall(r'^KERNEL (.+)$',replay,re.M), 'Replay totals')
    summary = f'{version}\nmathlib {rev}\nNamed source theorems {len(anchors)}\n'+stats
    (log/'audit.log').write_text(summary)
    (log/'replay.log').write_text(replay)
    (log/'signatures.txt').write_text(signatures)


if __name__ == '__main__':
    main()
