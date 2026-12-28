"""Check the local package contents and the exact inputs to the Lean run."""

import hashlib
import re
from pathlib import Path

root = Path(__file__).resolve().parent


def verify(path):
    seen = set()
    for row in (root / path).read_text().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", row)
        if not match:
            raise ValueError(row)
        digest, name = match.groups()
        if name in seen or ".." in Path(name).parts or Path(name).is_absolute():
            raise ValueError(name)
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError("Checksum mismatch " + name)
        seen.add(name)
    return seen


files = verify("SHA256SUMS")
sources = verify("results/sources.sha256")
lean = {p.relative_to(root).as_posix() for p in (root / "formal").glob("*.lean")}
if not (len(lean) == 238 and lean <= sources <= files):
    raise ValueError("Unexpected Lean source inventory")
print("All file checksums and Lean inputs match", len(files), len(sources))
