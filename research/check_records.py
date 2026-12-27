"""Check source fingerprints, Lean name mappings and recorded kernel totals without building."""
import csv
import hashlib
import re
from verify import HERE, PIN, SOURCES, closure, digest


def require(test, detail):
    if not test:
        raise ValueError(detail)


def check(root):
    names, _ = closure((root/'roots.txt').read_text().split())
    audit = root/'audit.txt'
    count = 0
    if audit.exists():
        lines = audit.read_text().splitlines()
        require(lines[0] == 'source-sha256 '+digest(names), root.name+' source fingerprint')
        require(lines[1].startswith('Lean (version 4.19.0,'), root.name+' toolchain')
        require(lines[2] == 'mathlib '+PIN, root.name+' library')
        require(lines[5].startswith('AUDIT modules='+str(len(names))+' '), root.name+' closure')
        require(lines[6]=='KERNEL '+lines[5][6:], root.name+' kernel')
        if len(lines) != 7:
            require(len(lines)==9, root.name+' audit length')
            reused = re.fullmatch(r'Reused ([0-9]+) local modules before full replay',lines[7])
            require(reused and int(reused[1])<=len(names), root.name+' reuse count')
            sha = hashlib.sha256((HERE/'recheck.py').read_bytes()).hexdigest()
            require(lines[8]=='recheck-sha256 '+sha, root.name+' recheck driver')
        require(set(re.findall(r'[\w.]+',lines[4])) ==
                {'AXIOMS','propext','Classical.choice','Quot.sound'}, root.name+' axioms')
        named = sum((SOURCES/(n+'.lean')).read_text().count('#print axioms ') for n in names)
        require(lines[3] == 'Named source theorems '+str(named), root.name+' names')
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
    print(root.name, len(names),'files,',count,'anchors,',
          'fingerprint matches' if audit.exists() else 'no local audit receipt')


if __name__ == '__main__':
    for path in sorted((HERE/'records').glob('*/roots.txt')):
        check(path.parent)
