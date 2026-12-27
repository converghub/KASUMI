"""Check all local modules from empty output, audit dependencies, kernel replay."""
import os
from pathlib import Path
import re
import sys
import subprocess
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from tempfile import TemporaryDirectory


root = Path(os.environ['root'])
out = Path(os.environ['out'])
dest = Path(sys.argv[1])
dest.mkdir(exist_ok=True,parents=True)
if list(out.glob('*.olean')):
    raise RuntimeError('Choose a new BUILD_DIR for a clean check')
sources = {f.stem:f.read_text() for f in sorted((root/'formal').glob('*.lean'))}
imports = {name:set(re.findall(r'^import (\S+)$',s,re.M)) for name,s in sources.items()}
external = set.union(*imports.values())-set(sources)
assert all(dep.startswith('Mathlib.') for dep in external)
order = TopologicalSorter({name:sorted(deps-external) for name,deps in imports.items()})
decls = []
for name,s in sources.items():
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|partial|implemented_by)\b',s):
        raise RuntimeError(f"forbidden declaration in {name}")
    expected = re.findall(r'^(?:theorem|lemma) (\S+)',s,re.M)
    anchors = re.findall(r'^#print axioms (\S+)',s,re.M)
    assert sorted(expected)==sorted(a.split('.')[-1] for a in anchors) and len(anchors)>0,name
    decls += anchors
assert len(decls)==len(set(decls))
version = subprocess.check_output(['lean','--version'],text=True)
assert 'version 4.19.0' in version
rev = subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True)
print(version.strip(),'mathlib',rev.strip(),flush=True)


def lean(*args):
    r = subprocess.run(['lean','--trust=0','-DwarningAsError=true','-j2',*args],text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if r.returncode or re.search(r'error:|warning:|sorryAx|panic!|PANIC|uncaught exception',r.stdout):
        raise RuntimeError(r.stdout)
    return r.stdout


def build(name):
    return lean('-R',root/'formal','-o',out/(name+'.olean'),root/'formal'/(name+'.lean'))


order.prepare()
names = []
logs = []
with ThreadPoolExecutor(max_workers=3) as pool:
    while order.is_active():
        layer = sorted(order.get_ready())
        logs.extend(pool.map(build,layer))
        print('built',' '.join(layer),flush=True)
        names.extend(layer)
        order.done(*layer)
log = ''.join(logs)
assert all(f"'{t}' depends on axioms:" in log or f"'{t}' does not depend" in log for t in decls)
(dest/'axioms.log').write_text(log)
array = lambda names: '#['+','.join(chr(96)+m for m in names)+']'
review = out/'Audit.lean'
review.write_text('import Lean\n'+''.join(f'import {name}\n' for name in names)+
                  'def auditedModules : Array Lean.Name := '+array(names)+'\n'+
                  'def declarations : Array Lean.Name := '+array(decls)+'\n'+
                  (root/'Audit.lean.in').read_text())
with ThreadPoolExecutor(max_workers=2) as pool:
    stats_job = pool.submit(lean,review)
    replay_job = pool.submit(lean,'--run',root/'Replay.lean',*names,*sorted(external))
    stats,_,sigs = stats_job.result().partition('THEOREM TYPES\n')
    replay = replay_job.result()
assert sigs and 'AXIOMS #[' in stats
assert all(f'REPLAY {m}\n' in replay for m in names)
record = re.findall(r'^AUDIT (.+)$',stats,re.M)
assert len(record)==1 and record==re.findall(r'^KERNEL (.+)$',replay,re.M),(stats,replay)
summary = version+'mathlib '+rev+f'Named source theorems {len(decls)}\n'+stats
(dest/'audit.log').write_text(summary)
(dest/'replay.log').write_text(replay)
(dest/'signatures.txt').write_text(sigs)
print(summary)
