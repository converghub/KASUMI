"""Audit a Lean example and its imports with the unmodified paper verifier.

Recompile the local closure in a private project. Only the entry file is
renamed to CheckedExample. Other examples in its import graph keep their
module names and must also have a #print axioms anchor for every named result.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from verify import HERE, PIN, PROOFS, SOURCES, closure, digest, paths


def sources(app):
    """Resolve example imports first, leaving formal and Mathlib imports to verify.py."""
    files = {p.stem: p for p in (HERE / "examples").glob("*.lean")}
    reserved = {p.stem.casefold() for p in SOURCES.glob("*.lean")}
    reserved.add("checkedexample")
    examples, imports, visiting = {}, set(), set()

    def visit(name):
        if name in examples:
            return
        if name in visiting:
            raise ValueError("cyclic example import: " + name)
        if name.casefold() in reserved:
            raise ValueError("module name collision: " + name)
        reserved.add(name.casefold())
        visiting.add(name)
        data = files[name].read_bytes()
        for dep in re.findall(r"^import (\S+)$", data.decode(), re.MULTILINE):
            if dep in files and re.fullmatch(r"[A-Za-z0-9_]+", dep):
                visit(dep)
            else:
                imports.add(dep)
        visiting.remove(name)
        examples[name] = data

    visit(app)
    local, _ = closure(imports)
    if any(name.casefold() == "checkedexample" for name in local):
        raise ValueError("module name collision: CheckedExample")
    return local, digest(local), examples


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("app", choices=sorted(p.stem for p in (HERE / "examples").glob("*.lean")))
    parser.add_argument("--keep", action="store_true", help="retain audited modules for numerical replay")
    opt = parser.parse_args()
    audit(opt.app, keep=opt.keep)


def audit(app, *, keep=False):
    """Return the private project only after a successful replay and source check."""
    local, before, examples = sources(app)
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
    names = list(local)
    for name, data in examples.items():
        module = "CheckedExample" if name == app else name
        (formal / (module + ".lean")).write_bytes(data)
        names.append(module)
    key = digest(sorted(names), proofs)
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
    cmd = [sys.executable, "-B", "verify.py", "example", "--record"]
    if keep:
        cmd.append("--keep")
    subprocess.run(cmd, check=True, cwd=project, env=env)
    if sources(app) != (local, before, examples):
        raise RuntimeError("source changed during example audit")
    if (roots / "audit.txt").read_text().splitlines()[0] != "source-sha256 " + key:
        raise RuntimeError("replayed sources differ from the snapshot")
    print("Verified", app, roots / "audit.txt")
    return project


if __name__ == "__main__":
    main()
