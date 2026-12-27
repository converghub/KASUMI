"""Typeset a KASUMI working paper using only embedded compiler fonts and local source."""
from pathlib import Path
import sys
import typst

ROOT = Path(__file__).resolve().parent
if typst.__version__ != "0.15.2":
    raise RuntimeError('Use typst==0.15.2')
args = sys.argv[1:]
for name in args or sorted(f.stem for f in (ROOT/'papers').glob('*.typ')
                           if f.stem not in ('style',) and not f.stem.startswith('_')):
    src = ROOT/'papers'/(name+'.typ')
    out = ROOT/'output/pdf'/(name+'.pdf')
    out.parent.mkdir(exist_ok=True, parents=True)
    try:
        data, warnings = typst.compile_with_warnings(str(src), root=str(ROOT),
                 ignore_system_fonts=True, timestamp=1798329600)
    except typst.TypstError as e:
        print(e.diagnostic, file=sys.stderr)
        raise SystemExit(1)
    if warnings:
        for w in warnings:
            print(w.diagnostic, file=sys.stderr)
        raise SystemExit(1)
    out.write_bytes(data)
    print(out.relative_to(ROOT), len(data), 'bytes')
