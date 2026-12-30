"""Recompile an article's Lean import closure, audit and replay it from scratch."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROOFS = HERE / 'proofs'
SOURCES = PROOFS / 'formal'
PIN = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'
AUDIT = ['Audit.lean.in', 'Replay.lean', 'proofs.py', 'mathdeps.py',
         'lean-toolchain', 'lakefile.toml']


def closure(roots):
    local, library = set(), set()

    def visit(name):
        if name in local:
            return
        if name.startswith('Mathlib.'):
            library.add(name)
            return
        if not re.fullmatch(r'[A-Za-z0-9_]+', name):
            raise ValueError(name)
        local.add(name)
        for dep in re.findall(r'^import (\S+)$', (SOURCES/(name+'.lean')).read_text(), re.MULTILINE):
            visit(dep)

    for name in roots:
        visit(name)
    return sorted(local), sorted(library)


def paths(local):
    return ['formal/'+n+'.lean' for n in local] + AUDIT


def digest(local, base=PROOFS):
    h = hashlib.sha256()
    for path in paths(local):
        h.update(path.encode() + b'\0' + hashlib.sha256((base/path).read_bytes()).digest())
    return h.hexdigest()


def replay_stack():
    """Set the main-thread stack only in the aggregate verification shell."""
    import resource

    # lean -s changes worker stacks. The kernel replay started by --run
    # also needs room on the main thread. Never lower a user's limit.
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    kib = 48 * 1024
    if hard != resource.RLIM_INFINITY:
        kib = min(kib, hard // 1024)
    if soft == resource.RLIM_INFINITY or soft >= kib * 1024:
        return ''
    return f'ulimit -Ss {kib}\n'


def main():
    if not __debug__:
        raise RuntimeError('Run Python without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    choices = sorted(p.parent.name for p in (HERE/'records').glob('*/roots.txt'))
    parser.add_argument('target', choices=choices + ['all'])
    parser.add_argument('--list', action='store_true', help='print the source closure and SHA-256')
    parser.add_argument('--record', action='store_true', help='save a summary after successful replay')
    parser.add_argument('--keep', action='store_true', help='retain compiled modules for examples')
    parser.add_argument('--reuse', action='store_true', help='reuse locally replayed artifacts and replay the whole target again')
    opt = parser.parse_args()
    record = HERE/'records'/opt.target
    if opt.target == 'all':
        roots = sorted(p.stem for p in SOURCES.glob('*.lean'))
    else:
        roots = (record/'roots.txt').read_text().split()
    local, library = closure(roots)
    if not local:
        raise ValueError('No local proofs')
    fingerprint = digest(local)
    print(opt.target, len(local), 'modules', fingerprint, flush=True)
    if opt.list:
        print('\n'.join(local))
        return
    gate = Path(os.environ.get('MATHLIB_PROJECT', PROOFS)).resolve()
    rev = subprocess.check_output(['git', '-C', str(gate/'.lake/packages/mathlib'),
                                   'rev-parse', 'HEAD'], text=True).strip()
    if rev != PIN:
        raise RuntimeError('Use mathlib '+PIN)
    work = HERE/'build'
    work.mkdir(exist_ok=True)
    lib = work/('mathlib-'+PIN)
    env = os.environ.copy()
    env.pop('PYTHONOPTIMIZE', None)
    env.pop('LEAN_PATH', None)
    python = sys.executable

    def lake(*args):
        subprocess.run(['lake', 'env', *args], cwd=gate, check=True, env=env)

    lake(python, str(PROOFS/'mathdeps.py'), str(lib), *library)
    logs = Path(tempfile.mkdtemp(dir=work, prefix=opt.target+'-'))
    print('Audit logs', logs, flush=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        src = Path(tmp)/'source'
        (src/'formal').mkdir(parents=True)
        out = Path(tmp)/'olean'
        out.mkdir()
        for path in paths(local):
            shutil.copyfile(PROOFS/path, src/path)
        if digest(local, src) != fingerprint:
            raise RuntimeError('Snapshot differs from source')
        env.update(root=str(src), out=str(out), LEAN_NUM_THREADS='2')
        script = HERE/'recheck.py' if opt.reuse else src/'proofs.py'
        stack = ''
        if opt.target == 'all':
            # The aggregate Audit.lean evaluates an array of over 10,000
            # names in Lean's interpreter. Use a larger worker stack in this
            # temporary build, preserving Lake's toolchain and every argument
            # (including --trust=0) from the per-paper verification drivers.
            launcher = Path(tmp)/'bin'/'lean'
            launcher.parent.mkdir()
            launcher.write_text('#!/bin/sh\nexec "$KASUMI_LEAN" -s65536 "$@"\n')
            launcher.chmod(0o700)
            stack = (replay_stack() +
                     'KASUMI_LEAN=$(type -P lean)\n'
                     'export KASUMI_LEAN PATH="$root/../bin:$PATH"\n')
        lake('bash', '-eu', '-c',
             stack + 'export LEAN_PATH="$out:$1:$LEAN_PATH"\nexec "$2" -B "$3" "$4"',
             'proof', str(lib), python, str(script), str(logs))
        if digest(local) != fingerprint:
            raise RuntimeError('Proof sources changed during replay')
        if opt.keep:
            out.rename(logs/'olean')
    result = (logs/'audit.log').read_text().strip().splitlines()
    replay = (logs/'replay.log').read_text().strip().splitlines()[-1]
    if not result[-1].startswith('AUDIT ') or result[-1][6:] != replay[7:]:
        raise RuntimeError('Replay differs from audit')
    summary = '\n'.join(['source-sha256 '+fingerprint, *result[:3], *result[-2:], replay])+'\n'
    if opt.reuse:
        reused = sum(n for _,n in json.loads((logs/'reuse.json').read_text()))
        helper = hashlib.sha256((HERE/'recheck.py').read_bytes()).hexdigest()
        summary += f'Reused {reused} local modules before full replay\nrecheck-sha256 {helper}\n'
    print(summary)
    if opt.keep:
        compiled = {n: hashlib.sha256((logs/'olean'/(n+'.olean')).read_bytes()).hexdigest()
                    for n in local}
        (logs/'compiled.json').write_text(json.dumps({'sources': fingerprint, 'modules': compiled},
                                                      indent=2, sort_keys=True)+'\n')
    if opt.record:
        record.mkdir(parents=True, exist_ok=True)
        (record/'audit.txt').write_text(summary)


if __name__ == '__main__':
    main()
