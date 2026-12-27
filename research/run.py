"""Run a Lean example using a retained, independently replayed set of local modules."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from verify import HERE, PROOFS, PIN, closure, digest


def artifact(app, imports):
    required, _ = closure(imports)
    for path in sorted((HERE/'build').glob('*/compiled.json'), reverse=True):
        meta = json.loads(path.read_text())
        objects = meta['modules']
        modules = sorted(objects)
        if not set(required).issubset(modules):
            continue
        if digest(modules) != meta['sources']:
            continue
        audit = (path.parent/'audit.log').read_text().splitlines()
        replay = (path.parent/'replay.log').read_text().splitlines()
        if (not audit[-1].startswith('AUDIT ') or replay[-1] != 'KERNEL '+audit[-1][6:] or
                sorted(x[7:] for x in replay if x.startswith('REPLAY ')) != modules):
            continue
        out = path.parent/'olean'
        if set(f.stem for f in out.glob('*.olean')) != set(modules):
            continue
        if not all(hashlib.sha256((out/(m+'.olean')).read_bytes()).hexdigest() == objects[m]
                   for m in required):
            continue
        return out
    raise SystemExit(f'Build the current sources first with python3 verify.py {app} --keep')


def main():
    choices = sorted(p.stem for p in (HERE/'examples').glob('*.lean'))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('app', choices=choices)
    opt = parser.parse_args()
    src = HERE/'examples'/(opt.app+'.lean')
    imports = re.findall(r'^import (\S+)$', src.read_text(), re.M)
    out = artifact(opt.app, imports)
    gate = Path(os.environ.get('MATHLIB_PROJECT', PROOFS)).resolve()
    rev = subprocess.check_output(['git','-C',str(gate/'.lake/packages/mathlib'),
                                   'rev-parse','HEAD'], text=True).strip()
    if rev != PIN:
        raise SystemExit('Use mathlib '+PIN)
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    lib = HERE/'build'/('mathlib-'+PIN)
    cmd = ['lake', 'env', 'bash', '-eu', '-c',
           'export LEAN_PATH="$1:$2:$LEAN_PATH"\n'
           'exec lean --trust=0 -DwarningAsError=true --run "$3"',
           'example', str(out), str(lib), str(src)]
    sys.exit(subprocess.run(cmd, env=env, cwd=gate).returncode)


if __name__ == '__main__':
    main()
