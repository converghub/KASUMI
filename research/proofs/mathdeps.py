"""Build missing, pinned mathlib modules locally. Run under lake env.
The mathlib checkout, its compiled modules and user caches are read only.
No use of the network. A fresh shadow tree refers to existing oleans.
"""
from pathlib import Path
import sys, subprocess, os, re
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter

project = Path.cwd()
source = (project/'.lake/packages/mathlib').resolve()
cache = source/'.lake/build/lib/lean'
dest = Path(sys.argv[1]).resolve()
dest.mkdir(exist_ok=True,parents=True)
env = dict(os.environ)
env["LEAN_PATH"]=str(dest)+":"+env["LEAN_PATH"]
needed = {}
def unit(name,suffix):
    return Path(*name.split('.')).with_suffix(suffix)
def visit(name):
    if name in needed or not name.startswith('Mathlib.'):return
    if (cache/unit(name,'.olean')).is_file():return
    file=source/unit(name,'.lean')
    assert file.is_file(),file
    deps=[m for m in re.findall(r'^import (\S+)',file.read_text(),re.M) if m.startswith("Mathlib.")]
    needed[name]=deps
    for m in deps:visit(m)
for m in sys.argv[2:]:visit(m)
print('Locally required mathlib modules',len(needed),flush=True)
for p in (cache/'Mathlib').rglob('*.olean'):
    f=dest/p.relative_to(cache)
    if f.is_symlink():
        if f.resolve()!=p.resolve():raise RuntimeError(f'wrong dependency {f}')
    elif not f.exists():
        f.parent.mkdir(parents=True,exist_ok=True)
        f.symlink_to(p)
def build(name):
    file=source/unit(name,'.lean')
    target=dest/unit(name,'.olean')
    if target.is_file():return
    assert not target.is_symlink()
    target.parent.mkdir(exist_ok=True,parents=True)
    r=subprocess.run(['lean','-j2','-DautoImplicit=false','-Dpp.unicode.fun=true','-DmaxSynthPendingDepth=3','-R',str(source),'-o',str(target),str(file)],env=env,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if r.returncode:raise RuntimeError(name+" "+r.stdout[:1500])
    print(name,flush=True)
order=TopologicalSorter({n:[d for d in deps if d in needed] for n,deps in needed.items()})
order.prepare()
with ThreadPoolExecutor(max_workers=4) as pool:
    while order.is_active():
        names=order.get_ready()
        list(pool.map(build,names))
        order.done(*names)
