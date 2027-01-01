"""Run the small kernel fixture and the audited grid program on CAE archives.

The first invocation builds from scratch. A subsequent invocation may use the
same locally audited Lean modules. --fresh does another full kernel replay.
The executable reader is a separate trust boundary from the general theorem.
"""

import argparse
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from verify import HERE, PIN, PROOFS, digest
from verify_example import audit, sources

APP = "grid_solution"
BUILD = HERE / "build"
EXPECTED = HERE / "records" / APP / "audit.txt"


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def unpack(path, folder):
    if path.suffix != ".gz":
        return path.resolve()
    dest = folder / "coupled-grid.txt"
    folder.mkdir()
    with gzip.open(path, "rb") as source, dest.open("xb") as receiver:
        shutil.copyfileobj(source, receiver)
    return dest.resolve()


def audit_signature(path):
    """The build target triple may differ. Keep every other audit field."""
    lines = path.read_text(encoding="utf-8").splitlines()
    match = re.fullmatch(
        r"Lean \(version 4\.19\.0, ([a-zA-Z0-9._-]+), commit 6caaee842e94, Release\)",
        lines[1],
    )
    if not match:
        raise ValueError("different Lean version or build")
    lines[1] = lines[1][: match.start(1)] + "<target>" + lines[1][match.end(1) :]
    return lines


def snapshot(project, inputs):
    """Match a local --keep result to the current source closure and record."""
    local, base, examples = inputs
    root = project / "proofs"
    if digest(local, root) != base:
        raise ValueError("different formal sources")
    names = list(local)
    for name, data in examples.items():
        module = "CheckedExample" if name == APP else name
        if (root / "formal" / (module + ".lean")).read_bytes() != data:
            raise ValueError("different grid sources")
        names.append(module)
    key = digest(sorted(names), root)
    receipt = project / "records" / "example" / "audit.txt"
    if audit_signature(receipt) != audit_signature(EXPECTED):
        raise ValueError("different grid audit")
    if receipt.read_text().splitlines()[0] != "source-sha256 " + key:
        raise ValueError("different source fingerprint")
    logs = list((project / "build").glob("example-*/compiled.json"))
    if len(logs) != 1:
        raise ValueError("expected a retained build")
    modules = logs[0].parent / "olean"
    if sorted(p.stem for p in modules.glob("*.olean")) != sorted(names):
        raise ValueError("compiled module set differs")
    hashes = {name: sha(modules / (name + ".olean")) for name in names}
    if json.loads(logs[0].read_text()) != {"sources": key, "modules": hashes}:
        raise ValueError("compiled modules differ from the kernel run")
    return key, modules


def obtain(inputs, fresh):
    if not fresh:
        for project in sorted(BUILD.glob("audit-" + APP + "-*")):
            try:
                if not project.is_symlink():
                    return project, snapshot(project, inputs)
            except (OSError, ValueError, IndexError):
                continue
    project = audit(APP, keep=True)
    return project, snapshot(project, inputs)


def rewrite(root, name):
    src = HERE / name
    original = src.read_text(encoding="utf-8")
    first = "import " + APP + "\n"
    if not original.startswith(first):
        raise ValueError("unexpected main import in " + name)
    # Only the root module is renamed by verify_example.py.
    out = root / name
    out.write_text("import CheckedExample\n" + original[len(first) :], encoding="utf-8")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "files", type=Path, nargs="+", help="case directories or coupled-grid.txt[.gz]"
    )
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument(
        "--benchmark",
        action="store_true",
        help="also require rational reconstruction of the published case, arrival and rotation",
    )
    opt = parser.parse_args()
    if not __debug__:
        raise RuntimeError("please run without -O")
    paths = [p / "coupled-grid.txt" if p.is_dir() else p for p in opt.files]
    before = {p: sha(p) for p in paths}
    programs = {
        name: sha(HERE / name) for name in ("check_grid.lean", "replay_grid.lean")
    }
    gate = Path(os.environ.get("MATHLIB_PROJECT", PROOFS)).resolve()
    rev = subprocess.check_output(
        ["git", "-C", str(gate / ".lake/packages/mathlib"), "rev-parse", "HEAD"],
        text=True,
    ).strip()
    if rev != PIN:
        raise ValueError("use mathlib " + PIN)
    inputs = sources(APP)
    project, (key, modules) = obtain(inputs, opt.fresh)
    print("Verified source", key, flush=True)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("PYTHONOPTIMIZE", None)
    with TemporaryDirectory(dir=BUILD) as work:
        fixture, cli = [rewrite(Path(work), name) for name in programs]
        cases = [unpack(p, Path(work) / str(i)) for i, p in enumerate(paths)]
        signatures = {p: sha(case) for p, case in zip(paths, cases, strict=True)}
        # All paths are passed positionally. Let Lake supply the exact toolchain.
        cmd = (
            'export LEAN_PATH="$1:$2:$LEAN_PATH"\n'
            "shift 2\n"
            'lean --trust=0 -DwarningAsError=true -j2 "$1"\n'
            "shift\n"
            'exec lean --trust=0 -DwarningAsError=true -j7 --run -- "$@"'
        )
        subprocess.run(
            [
                "lake",
                "env",
                "bash",
                "-eu",
                "-c",
                cmd,
                "grid",
                str(modules),
                str(BUILD / ("mathlib-" + PIN)),
                str(fixture),
                str(cli),
                *(["--benchmark"] if opt.benchmark else []),
                *(str(case) for case in cases),
            ],
            cwd=gate,
            env=env,
            check=True,
        )
        for p, case in zip(paths, cases, strict=True):
            if sha(case) != signatures[p]:
                raise RuntimeError("decompressed archive changed during replay")
    if sources(APP) != inputs or snapshot(project, inputs) != (key, modules):
        raise RuntimeError("proofs or modules changed during grid replay")
    if any(sha(HERE / p) != sig for p, sig in programs.items()):
        raise RuntimeError("grid reader changed during replay")
    for p, sig in before.items():
        if sha(p) != sig:
            raise RuntimeError("grid archive changed during replay")
        print("Grid archive", signatures[p], p, flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as exc:
        sys.exit("Grid replay failed: " + str(exc))
