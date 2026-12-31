"""Generate, compile and replay a WP 43 field certificate for a material grid."""

import argparse
import csv
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from examples import evolve
from verify import HERE, PIN, PROOFS, closure, digest, paths


def snapshot(source, project):
    """Build the exact local dependency graph consumed by verify.py."""
    examples = {name: (HERE / "examples" / (name + ".lean")).read_bytes()
                for name in ("evolve_grid", "evolve_shear")}
    modules = list(examples)
    dependencies = [item for data in examples.values()
                    for item in re.findall(r"^import (\S+)$", data.decode(), re.MULTILINE)]
    local, _ = closure(dependencies)
    before = digest(local)
    examples["CertifiedGrid"] = source.encode()
    if set(examples) & set(local):
        raise ValueError("module collision")
    if re.findall(r"^import (\S+)$", source, re.MULTILINE) != modules:
        raise ValueError("unexpected grid imports")
    proofs = project / "proofs"
    formal = proofs / "formal"
    formal.mkdir(parents=True)
    for path in paths(local):
        shutil.copyfile(PROOFS / path, proofs / path)
    if digest(local, proofs) != before:
        raise RuntimeError("proof imports changed during the snapshot")
    for name, data in examples.items():
        (formal / (name + ".lean")).write_bytes(data)
    records = project / "records" / "grid"
    records.mkdir(parents=True)
    (records / "roots.txt").write_text("CertifiedGrid\n")
    shutil.copyfile(HERE / "verify.py", project / "verify.py")
    return digest(sorted(local + list(examples)), proofs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    args = parser.parse_args()
    try:
        raw = args.csv.read_bytes()
        axes, data = evolve.grid(StringIO(raw.decode("utf-8"), newline=""))
        source = evolve.lean_case(axes, data)
    except (OSError, ValueError, csv.Error) as exc:
        parser.error(str(exc))
    work = HERE / "build"
    work.mkdir(exist_ok=True)
    project = Path(tempfile.mkdtemp(prefix="evolve-case-", dir=work))
    key = snapshot(source, project)
    cache = work / ("mathlib-" + PIN)
    cache.mkdir(exist_ok=True)
    (project / "build").mkdir()
    (project / "build" / cache.name).symlink_to(cache, target_is_directory=True)
    env = os.environ.copy()
    env["MATHLIB_PROJECT"] = str(Path(env.get("MATHLIB_PROJECT", PROOFS)).resolve())
    subprocess.run([sys.executable, "-B", "verify.py", "grid", "--record"],
                   cwd=project, env=env, check=True)
    audit = project / "records" / "grid" / "audit.txt"
    if audit.read_text().splitlines()[0] != "source-sha256 " + key:
        raise RuntimeError("replayed sources differ from the snapshot")
    if args.csv.read_bytes() != raw:
        raise RuntimeError("input grid changed during replay")
    print(json.dumps({**evolve.report(axes, data), "csvSHA256": sha256(raw).hexdigest(),
                      "case": project / "proofs" / "formal" / "CertifiedGrid.lean",
                      "audit": audit}, indent=2, default=str))


if __name__ == "__main__":
    main()
