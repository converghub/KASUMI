"""Local command-line interface and isolated simulation worker for KASUMI CAE."""

import argparse
import json
import os
import subprocess
import sys
import traceback
from pathlib import Path

import project as pr


def calculate(folder, worker=False, *, quiet=False):
    def progress(fraction, message, status="running"):
        f = max(0.0, min(1.0, float(fraction)))
        pr.store(
            folder / "progress.json",
            {"state": status, "fraction": f, "message": str(message), "at": pr.now()},
        )
        if not worker:
            print(f"{f:6.1%}  {message}", file=sys.stderr, flush=True)

    try:
        progress(0, "入力を確認")
        result = pr.execute(folder, progress)
    except (
        ArithmeticError,
        RuntimeError,
        ValueError,
        OSError,
        KeyError,
        TypeError,
        IndexError,
        MemoryError,
    ) as exc:
        progress(0, str(exc)[:360] or type(exc).__name__, "error")
        if worker:
            traceback.print_exc()
        return 2
    progress(1, "計算終了", "done")
    if not worker and not quiet:
        print(
            json.dumps(
                dict(
                    model=pr.load(folder / "case.json")["model"],
                    primary=result["primary"],
                    **result["quality"],
                ),
                ensure_ascii=False,
            )
        )
    return 0 if result["quality"]["passed"] else 1


def run(args):
    label = args.label
    suffix, payload = "", None
    if args.case:
        if args.model or args.preset is not None:
            raise ValueError("--case と解析の種類・例題番号は同時に指定できません。")
        src = args.case / "case.json" if args.case.is_dir() else args.case
        cfg = pr.load(src)
        model = cfg["model"]
        p = pr.saved_parameters(model, cfg["parameters"]).copy()
        label = label or cfg["label"]
    else:
        model = args.model
        p = pr.select(model, args.preset if args.preset is not None else 0)
    for arg in args.set:
        k, sep, v = arg.partition("=")
        if not sep or k not in p or not v:
            raise ValueError(f"解析条件を確認してください  {arg}")
        p[k] = v if isinstance(p[k], str) else float(v)
    if args.case and not args.geometry and p.get("shape") in pr.EXTENSIONS:
        suffix, payload = pr.read_geometry(src.parent, cfg)
    if args.geometry:
        suffix = args.geometry.suffix
        with args.geometry.open("rb") as f:
            payload = f.read(pr.MAX_BYTES + 1)
    if args.refine:
        import refinement

        result = refinement.run(args.out, model, p, label, suffix, payload, calculate)
        print(json.dumps(result, ensure_ascii=False))
        return 0 if result["passed"] else 1
    pr.create(args.out, model, p, label, suffix, payload)
    return calculate(args.out)


def main():
    for k in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[k] = "1"
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    a = sub.add_parser(
        "run", help="solve into a new directory, exit 1 on a missed engineering target"
    )
    a.add_argument("model", choices=list(pr.SPECS), nargs="?")
    a.add_argument("--out", type=Path, required=True)
    a.add_argument("--label", default="")
    a.add_argument("--case", type=Path, help="case.json or saved case directory")
    a.add_argument("--preset", type=int, help="zero-based preset index")
    a.add_argument("--set", metavar="KEY=VALUE", action="append", default=[])
    a.add_argument("--geometry", type=Path)
    a.add_argument(
        "--refine", action="store_true",
        help="retain the base calculation and retry missed targets in separate folders",
    )
    a = sub.add_parser(
        "verify", help="check saved files and applicable projection certificates"
    )
    a.add_argument("directory", type=Path)
    a.add_argument(
        "--lean",
        action="store_true",
        help="also run the Lean grid replay and small kernel fixture (coupled only)",
    )
    a.add_argument(
        "--fresh",
        action="store_true",
        help="rebuild the entire Lean proof closure with --lean",
    )
    a.add_argument(
        "--benchmark",
        action="store_true",
        help="with --lean, also verify the published sphere, initial vortex, rays and rotation",
    )
    a = sub.add_parser(
        "worker", help="internal child process for the local application"
    )
    a.add_argument("folder", type=Path)
    a = sub.add_parser(
        "thermo",
        help="certify shock heating from an exact caloric CSV, exit 1 on a proved contradiction",
    )
    a.add_argument("--table", type=Path, required=True)
    a.add_argument("--out", type=Path, required=True)
    a.add_argument("--left", type=int, default=1, help="upstream row, starting at 1")
    a.add_argument("--right", type=int, default=2, help="downstream row, starting at 1")
    a.add_argument(
        "--t", default="", help="reciprocal of a global Hessian bound, e.g. 1/3"
    )
    a.add_argument("--pressure", default="0", help="strict pressure floor at the query")
    a.add_argument(
        "--temperature", default="0", help="strict temperature floor at the query"
    )
    a.add_argument("--digits", type=int, default=12)
    a = sub.add_parser(
        "verify-thermo",
        help="check a saved certificate without invoking Lean or the search",
    )
    a.add_argument("directory", type=Path)
    a = sub.add_parser(
        "survey", help="recover the signed arc budget from three or five readings alone"
    )
    a.add_argument("--table", type=Path, required=True)
    a.add_argument("--out", type=Path, required=True)
    a.add_argument("--layers", type=int, help="target spatial layers per material")
    a.add_argument("--steps", type=int, help="target time steps")
    a.add_argument("--sweeps", type=int, help="target residual sweeps per step")
    a = sub.add_parser(
        "verify-survey", help="recompute a standalone measurement inversion"
    )
    a.add_argument("directory", type=Path)
    a = sub.add_parser("flux", help="bound normal-shock heat flux from a velocity drop")
    a.add_argument("--gamma", required=True, help="ratio of specific heats, above one")
    a.add_argument("--rho", required=True, help="upstream density")
    a.add_argument("--drop", required=True, help="positive normal velocity decrease")
    a.add_argument("--mach", help="upstream shock-relative normal Mach, above one")
    a.add_argument("--heat", help="measured thermal flux after isentropic subtraction")
    a.add_argument("--terms", type=int, default=32, help="retained terms from 0 to 256")
    a.add_argument("--out", type=Path, help="new directory for replay and Lean proof")
    a = sub.add_parser("verify-flux", help="replay a saved normal-shock calculation")
    a.add_argument("directory", type=Path)
    a = sub.add_parser("serve", help="start loopback application")
    a.add_argument("--root", type=Path, default=pr.ROOT / "build" / "runs")
    a.add_argument("--open", action="store_true")
    a.add_argument("--parent", type=int)
    sub.add_parser("models", help="export parameters and example cases as JSON")
    args = parser.parse_args()
    try:
        if args.action == "run":
            return run(args)
        if args.action == "verify":
            if not (args.directory / "case.json").exists() and (args.directory / "refinement.json").is_file():
                import refinement

                if args.lean or args.fresh or args.benchmark:
                    raise ValueError("連成格子の Lean 検査は個別の計算記録を指定してください。")
                result = refinement.verify(args.directory)
                print(json.dumps(result, ensure_ascii=False))
                return int(not result["passed"])
            if args.fresh and not args.lean:
                raise ValueError("--fresh は --lean と一緒に指定してください。")
            if args.benchmark and not args.lean:
                raise ValueError("--benchmark は --lean と一緒に指定してください。")
            saved = pr.load(args.directory / "receipt.json") if args.lean else None
            status = pr.verify(args.directory)
            if args.lean:
                if not status.get("coupled"):
                    raise ValueError("--lean の対象は三相連成の計算です。")
                reader = pr.ROOT.parent / "research" / "replay_grid.py"
                path = args.directory / "coupled-grid.txt"
                if path.is_symlink() or pr.digest(path) != saved["files"][path.name]:
                    raise ValueError("Lean 検査の前に格子記録が変更されました。")
                command = [sys.executable, "-B", str(reader)]
                if args.fresh:
                    command.append("--fresh")
                if args.benchmark:
                    command.append("--benchmark")
                result = subprocess.run(
                    [*command, str(path.resolve())], check=False, stdout=sys.stderr
                )
                if (
                    result.returncode
                    or pr.load(args.directory / "receipt.json") != saved
                    or {p.name: pr.digest(p) for p in pr.datafiles(args.directory)}
                    != saved["files"]
                ):
                    raise ValueError("Lean の格子記録検査に失敗しました。")
                status["lean_grid"] = True
                if args.benchmark:
                    status["lean_benchmark"] = True
            print(json.dumps(status, ensure_ascii=False))
            return int(not status["passed"])
        if args.action == "worker":
            return calculate(args.folder, True)
        if args.action in ("thermo", "verify-thermo"):
            from solvers import thermo_archive as ta

            if args.action == "thermo":
                raw = ta.read(args.table, ta.CASE_BYTES).decode("utf-8-sig")
                result, files = ta.analyze(
                    {
                        "table": raw,
                        "left": args.left,
                        "right": args.right,
                        "t": args.t,
                        "pressure": args.pressure,
                        "temperature": args.temperature,
                        "digits": args.digits,
                    }
                )
                ta.save(args.out, files)
            else:
                result = ta.verify(args.directory)
            print(
                json.dumps(
                    {
                        "status": result["status"],
                        "rows": result["rows"],
                        "heat": result.get("heat"),
                        "certificate": "checked",
                        "lean": "source only",
                    },
                    ensure_ascii=False,
                )
            )
            return int(args.action == "thermo" and result["status"] == "inconsistent")
        if args.action in ("survey", "verify-survey"):
            from solvers import survey_archive as sa

            if args.action == "survey":
                result = sa.run(
                    args.table, args.out, args.layers, args.steps, args.sweeps
                )
            else:
                result = sa.verify(args.directory)
            print(
                json.dumps(
                    {
                        "compatibility": result["compatibility"]["kind"],
                        "joint": result["joint"]["kind"],
                        "exact_minimax": [
                            k
                            for k, v in result["joint"]["estimates"].items()
                            if v["optimal"]
                        ],
                        **{
                            k: result[k]
                            for k in (
                                "status",
                                "mode",
                                "grid",
                                "saved_limit",
                                "inconsistent",
                            )
                        },
                    },
                    ensure_ascii=False,
                )
            )
            return int(args.action == "survey" and result["status"] == "inconsistent")
        if args.action in ("flux", "verify-flux"):
            from solvers import cubic_archive

            if args.action == "flux":
                result, files = cubic_archive.analyze(
                    {
                        key: getattr(args, key)
                        for key in ("gamma", "rho", "drop", "mach", "terms", "heat")
                    }
                )
                if args.out:
                    cubic_archive.save(args.out, files)
            else:
                result = cubic_archive.verify(args.directory)
            print(json.dumps(result, ensure_ascii=False, indent=2))
            return int(args.action == "flux" and result["compatibility"] == "excluded")
        if args.action == "models":
            print(json.dumps(pr.SPECS, ensure_ascii=False, indent=2))
        if args.action == "serve":
            from local_server import serve

            serve(args.root, args.open, args.parent)
    except (
        OSError,
        ValueError,
        KeyError,
        RuntimeError,
        ArithmeticError,
        TypeError,
    ) as exc:
        print("KASUMI", exc, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
