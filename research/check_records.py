"""Check source fingerprints, Lean name mappings and recorded kernel totals without building."""
import csv
import hashlib
import re

from verify import HERE, PIN, SOURCES, closure, digest


def require(test, detail):
    if not test:
        raise ValueError(detail)


def check(root, *, aggregate=False):
    roots = (sorted(p.stem for p in SOURCES.glob('*.lean')) if aggregate
             else (root/'roots.txt').read_text().split())
    names, _ = closure(roots)
    audit = root/'audit.txt'
    recorded = audit.exists()
    if aggregate:
        require(recorded, 'Missing aggregate audit')
    count = 0
    if recorded:
        lines = audit.read_text().splitlines()
        require(len(lines) in (7, 9), root.name+' audit length')
        require(lines[0] == 'source-sha256 '+digest(names), root.name+' source fingerprint')
        require(lines[1].startswith('Lean (version 4.19.0,'), root.name+' toolchain')
        require(lines[2] == 'mathlib '+PIN, root.name+' library')
        stats = re.fullmatch(r'AUDIT modules=(\d+) safe=(\d+) theorems=(\d+) '
                             r'skipped_nonproofs=\d+ identical_theorem_copies=\d+', lines[5])
        require(stats and int(stats[1]) == len(names), root.name+' closure')
        require(lines[6]=='KERNEL '+lines[5][6:], root.name+' kernel')
        if len(lines)==9:
            reused = re.fullmatch(r'Reused ([0-9]+) local modules before full replay',lines[7])
            require(reused and int(reused[1])<=len(names), root.name+' reuse count')
            sha = hashlib.sha256((HERE/'recheck.py').read_bytes()).hexdigest()
            require(lines[8]=='recheck-sha256 '+sha, root.name+' recheck driver')
        require(set(re.findall(r'[\w.]+',lines[4])) ==
                {'AXIOMS','propext','Classical.choice','Quot.sound'}, root.name+' axioms')
        named = sum((SOURCES/(n+'.lean')).read_text().count('#print axioms ') for n in names)
        require(lines[3] == 'Named source theorems '+str(named), root.name+' names')
        require(0 < named <= int(stats[3]) <= int(stats[2]), root.name+' theorem counts')
    claims = root/'claims.tsv'
    if claims.exists():
        with claims.open() as f:
            for row in csv.DictReader(f, delimiter='\t'):
                mod, decl = row['module'], row['declaration']
                require(mod in names, mod+' not in closure')
                anchor = '#print axioms '+decl
                require(anchor in (SOURCES/(mod+'.lean')).read_text().splitlines(), anchor)
                count += 1
        require(count > 0, root.name+' empty claims')
    label = f'{named} named theorems,' if aggregate else f'{count} claim anchors,'
    print(root.name, len(names),'files,',label,
          'fingerprint matches' if recorded else 'no local audit receipt')
    return names if recorded else []


def check_all():
    covered = set()
    for path in sorted((HERE/'records').glob('*/roots.txt')):
        if path.parent.name != 'all':
            covered.update(check(path.parent))
    # Never let the aggregate count as its own coverage, even if a stray
    # roots.txt is present. Papers can share entire dependency subgraphs.
    corpus = set(check(HERE/'records'/'all', aggregate=True))
    require(covered == corpus, 'Audit coverage mismatch: '+', '.join(sorted(corpus ^ covered)))


if __name__ == '__main__':
    check_all()
