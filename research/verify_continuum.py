"""Replay the continuum entry and the rational frame application in one kernel.

By default audit the entry from scratch. --base accepts a completed private
verify_example.py continuum_result --keep build for the first stage. The
second stage uses recheck.py to validate the original object digests and
replay every theorem together with the added application.
"""
import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import mkdtemp

from verify import HERE, PIN, PROOFS, digest, paths
from verify_example import audit, sources

ENTRY = "continuum_result"
APP = "check_continuum"
BUILD = HERE / "build"


def snapshot(root):
    local, original, examples = sources(ENTRY)
    formal = root / "formal"
    formal.mkdir(parents=True)
    for path in paths(local):
        shutil.copyfile(PROOFS / path, root / path)
    if digest(local, root) != original:
        raise RuntimeError("formal sources changed")
    modules = list(local)
    for name, src in examples.items():
        module = "CheckedExample" if name == ENTRY else name
        (formal / (module + ".lean")).write_bytes(src)
        modules.append(module)
    src = (HERE / (APP + ".lean")).read_bytes()
    if not src.startswith(b"import continuum_result\n") or APP in modules:
        raise ValueError("unexpected application import or name")
    (formal / (APP + ".lean")).write_bytes(b"import CheckedExample\n" + src.split(b"\n", 1)[1])
    return sorted(modules), (local, original, examples), src


def check(base):
    project = Path(mkdtemp(prefix="audit-frame-", dir=BUILD))
    proofs = project / "proofs"
    modules, inputs, src = snapshot(proofs)
    receipt = base / "records" / "example" / "audit.txt"
    if receipt.read_text().splitlines()[0] != "source-sha256 " + digest(modules, proofs):
        raise RuntimeError("base and continuum closure differ")
    retained, = (base / "build").glob("example-*/compiled.json")
    record = project / "records" / "frame"
    record.mkdir(parents=True)
    (record / "roots.txt").write_text(APP + "\n")
    cache = project / "build"
    cache.mkdir()
    (cache / "base").symlink_to(retained.resolve().parent, target_is_directory=True)
    lib = "mathlib-" + PIN
    (cache / lib).symlink_to(BUILD / lib, target_is_directory=True)
    for script in ("verify.py", "recheck.py"):
        shutil.copyfile(HERE / script, project / script)
    env = os.environ.copy()
    env["MATHLIB_PROJECT"] = str(Path(env.get("MATHLIB_PROJECT", PROOFS)).resolve())
    key = digest(sorted(modules + [APP]), proofs)
    subprocess.run(
        [sys.executable, "-B", "verify.py", "frame", "--reuse", "--record"],
        cwd=project, env=env, check=True,
    )
    report = record / "audit.txt"
    if report.read_text().splitlines()[0] != "source-sha256 " + key:
        raise RuntimeError("frame audit fingerprint mismatch")
    if sources(ENTRY) != inputs or (HERE / (APP + ".lean")).read_bytes() != src:
        raise RuntimeError("source changed during replay")
    print("Verified", APP, report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path)
    options = parser.parse_args()
    check(options.base or audit(ENTRY, keep=True))
