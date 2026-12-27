"""Address and undefined-behavior checks on the patched solver paths."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from variants import HERE, METHODS, stage


def main():
    with tempfile.TemporaryDirectory(prefix="scaled-pressure-sanitize-") as tmp:
        for name in METHODS[1:]:
            dest = Path(tmp) / name
            stage(dest, name)
            for backend in (["radix2", "vDSP"] if sys.platform == "darwin" else ["radix2"]):
                opts = ["-DKASUMI_PORTABLE"] if backend == "radix2" else ["-framework", "Accelerate"]
                exe = dest / backend
                cmd = [os.environ.get("CXX", "clang++"), "-std=c++17", "-Wall", "-Wextra",
                       "-Wpedantic", "-Werror", "-O1", "-g", "-ffp-contract=off",
                       "-fno-sanitize-recover=all", "-fsanitize=address,undefined", "-I", dest,
                       *opts, HERE / "sanity.cpp", "-o", exe]
                print(name, backend, flush=True)
                subprocess.run(cmd, check=True)
                subprocess.run([exe], check=True, env=dict(os.environ, VECLIB_MAXIMUM_THREADS="1"))


if __name__ == "__main__":
    main()
