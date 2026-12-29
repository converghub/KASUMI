"""Audit a standalone Lean example and its imports with the unmodified paper verifier.

Recompile the local closure in a private project, including the example's
main declaration. Executables with the same entry point are kept apart.
The example must have a #print axioms anchor for every named result.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from verify import HERE, PIN, PROOFS, closure, digest, paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("app", choices=sorted(p.stem for p in (HERE / "examples").glob("*.lean")))
    app = parser.parse_args().app
    src = HERE / "examples" / (app + ".lean")
    data = src.read_bytes()
    imports = re.findall(r"^import (\S+)$", data.decode(), re.MULTILINE)
    local, _ = closure(imports)
    before = digest(local)
    if "CheckedExample" in local:
        raise ValueError("module name collision")
    work = HERE / "build"
    work.mkdir(exist_ok=True)
    project = Path(tempfile.mkdtemp(prefix=f"audit-{app}-", dir=work))
    proofs = project / "proofs"
    formal = proofs / "formal"
    formal.mkdir(parents=True)
    for path in paths(local):
        shutil.copyfile(PROOFS / path, proofs / path)
    if digest(local, proofs) != before:
        raise RuntimeError("imports changed while taking the snapshot")
    (formal / "CheckedExample.lean").write_bytes(data)
    roots = project / "records" / "example"
    roots.mkdir(parents=True)
    (roots / "roots.txt").write_text("CheckedExample\n")
    shutil.copyfile(HERE / "verify.py", project / "verify.py")
    cache = work / ("mathlib-" + PIN)
    cache.mkdir(exist_ok=True)
    (project / "build").mkdir()
    (project / "build" / cache.name).symlink_to(cache, target_is_directory=True)
    env = os.environ.copy()
    env["MATHLIB_PROJECT"] = str(Path(env.get("MATHLIB_PROJECT", PROOFS)).resolve())
    subprocess.run([sys.executable, "-B", "verify.py", "example", "--record"],
                   check=True, cwd=project, env=env)
    if digest(local) != before or src.read_bytes() != data:
        raise RuntimeError("source changed during example audit")
    print("Verified", app, roots / "audit.txt")


if __name__ == "__main__":
    main()
