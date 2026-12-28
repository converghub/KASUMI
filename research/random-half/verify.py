"""Rebuild a private snapshot and replay every local theorem with Lean 4.19."""
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "formal"
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=False)
JOBS = max(1, int(os.getenv("FLUX_JOBS", "3")))
TOOLS = ("verify.sh", "verify.py", "Audit.lean", "Replay.lean", "lean-toolchain",
         "lakefile.toml", "lake-manifest.json")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(*args):
    proc = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, f"{args[0]} failed ({proc.returncode}):\n{proc.stdout}")
    return proc.stdout


def lean(*args):
    report = run("lean", "--trust=0", "-DwarningAsError=true", "-j2", *args)
    require(not re.search(r"error:|warning:|sorryAx|PANIC|panic!|uncaught exception", report), report)
    return report


def inputs():
    files = sorted(SRC.rglob("*.lean")) + [ROOT / f for f in TOOLS]
    return {p.relative_to(ROOT): p.read_bytes() for p in files}


snapshot = inputs()
names = {}
imports = {}
n_roots = n_private = 0
for path, data in snapshot.items():
    if path.parent == Path("."):
        continue
    require(path.parent == Path("formal") and re.fullmatch(r"[A-Za-z]\w*", path.stem),
            f"Expected one top-level module per file in formal/: {path}")
    text = data.decode()
    name = path.stem
    require(not re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|partial)\b", text),
            f"Forbidden proof token in {path}")
    names[name] = text
    imports[name] = set(re.findall(r"^import\s+([.\w]+)", text, re.M))
    n_roots += len(re.findall(r"^(?:@\[.*?\] +)?(?:private +)?(?:theorem|lemma) +", text, re.M))
    n_private += len(re.findall(r"^(?:@\[.*?\] +)?private +(?:theorem|lemma) +", text, re.M))
external = set().union(*imports.values()) - names.keys()
require(names and external and all(n.startswith("Mathlib.") for n in external),
        f"Unexpected imports: {sorted(external)}")
release = snapshot[Path("lean-toolchain")].decode().strip().split(":v")[-1]
require(run("lean", "-V").strip() == release == "4.19.0", "Incorrect Lean release")
header = run("lean", "--version")
manifest = json.loads(snapshot[Path("lake-manifest.json")])
packages = {p["name"]: p["rev"] for p in manifest["packages"]}
require(packages["mathlib"] == "c44e0c8ee63ca166450922a373c7409c5d26b00b", "Wrong mathlib pin")
for package, rev in sorted(packages.items()):
    repo = Path(manifest["packagesDir"]) / package
    require(run("git", "-C", repo, "rev-parse", "HEAD").strip() == rev, f"Wrong {package} revision")
    require(not run("git", "-C", repo, "status", "--porcelain", "-uno").strip(),
            f"Modified tracked files in {package}")
    header += f"{package} {rev}\n"
header += ("Clean compilation with warnings as errors and --trust=0.\n"
           "The upstream Lean and package binaries are trusted. Local proofs are replayed.\n"
           f"Source theorems/lemmas={n_roots} private={n_private} public={n_roots-n_private}\n")
with tempfile.TemporaryDirectory(prefix="kasumi-flux-") as tmp:
    work = Path(tmp)
    build, source = work / "build", work / "formal"
    build.mkdir()
    source.mkdir()
    for path, data in snapshot.items():
        (work / path).write_bytes(data)
    os.environ["LEAN_PATH"] = str(build) + os.pathsep + os.environ["LEAN_PATH"]

    def compile_one(mod):
        report = lean("-R", source, "-o", build / (mod + ".olean"), source / (mod + ".lean"))
        n_expected = len(re.findall(r"^#print axioms ", names[mod], re.M))
        n_seen = report.count("depends on axioms:") + report.count("does not depend on any axioms")
        require(n_seen == n_expected, f"Incomplete axiom report for {mod}")
        return report

    todo, running, logs = set(names), {}, {}
    with cf.ThreadPoolExecutor(max_workers=JOBS) as pool:
        while todo or running:
            for m in sorted(todo):
                if len(running) == JOBS:
                    break
                if not (imports[m] & names.keys()) - logs.keys():
                    running[pool.submit(compile_one, m)] = m
                    todo.remove(m)
            require(running, "Cyclic local imports")
            for f in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                m = running.pop(f)
                logs[m] = f.result()
                print(f"{len(logs)}/{len(names)} {m}", flush=True)
    (OUT / "build.log").write_text(header + "".join(f"\n[{m}]\n{logs[m]}" for m in names))
    review = work / "Review.lean"
    review.write_text("import Lean\n" + "".join(f"import {m}\n" for m in names) +
                      "def auditedModules : Array Lean.Name := #[" +
                      ",".join(chr(96) + m for m in names) + "]\n" +
                      (work / "Audit.lean").read_text())
    with cf.ThreadPoolExecutor(max_workers=min(JOBS, 2)) as pool:
        audit = pool.submit(lean, review)
        replay = pool.submit(lean, "--run", work / "Replay.lean", *names, *sorted(external))
    stats, marker, signatures = audit.result().partition("THEOREM TYPES\n")
    kernel = replay.result()
    require(marker and "AXIOMS #[" in stats, "Missing Lean dependency audit")
    require(all(f"REPLAY {m}\n" in kernel for m in names), "Incomplete kernel replay")
    records = re.findall(r"^AUDIT (.+)$", stats, re.M)
    require(len(records) == 1 and records == re.findall(r"^KERNEL (.+)$", kernel, re.M),
            f"Audit and replay disagree:\n{stats}\n{kernel}")
    require(snapshot == inputs(), "Source files changed during verification. Run again.")
    (OUT / "types.txt").write_text(signatures.rstrip("\n") + "\n")
    (OUT / "replay.log").write_text(kernel)
    (OUT / "audit.txt").write_text(header + stats + "KERNEL " + records[0] + "\n")
    (OUT / "sources.sha256").write_text("".join(
        hashlib.sha256(data).hexdigest() + "  " + str(path) + "\n"
        for path, data in snapshot.items()))
    print(header.splitlines()[0])
    print(header.splitlines()[-1])
    print(*stats.splitlines()[-2:], "KERNEL " + records[0], sep="\n")
