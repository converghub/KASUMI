#!/usr/bin/env python3
"""Recompute the WP 11 tables using the Python standard library.

The default reads archived measurements. --exact compares fresh Lean reports and
packet fingerprints. --grid RUN compares a fresh complete native run (the run/
subdirectory printed by run_grid.py --full), reporting its timing separately.
"""
import argparse
import csv
import hashlib
import json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
BUILD = HERE.parents[1] / "build/pressure-correction"
EPS = Q(1, 10**9)


def require(condition, *context):
    if not condition:
        raise ValueError(context)


def rows(path):
    with path.open(encoding="utf-8", newline="") as file:
        return list(csv.DictReader(file))


def index(data, *names):
    out = {tuple(r[k] for k in names): r for r in data}
    require(len(out) == len(data), "duplicate index", names)
    return out


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pressure():
    meta = json.loads((DATA / "configuration.json").read_text())
    band = index(rows(DATA / "band.csv"), "case", "frame", "method")
    raw = (DATA / "band.csv").read_text().replace("\n", "\r\n").encode()
    require(sha(raw) == meta["pressure_archive"], "pressure archive")
    for name, digest in meta["sha256"].items():
        require(sha((HERE / "grid" / name).read_bytes()) == digest, name)
    require(meta["cap"] == 3000 and meta["eps"] == 1e-9, "gate")
    require(meta["random_order_seed"] == 59138 and meta["fft"] == "vDSP", "timing conditions")
    failures = {k for k, v in band.items() if v["status"] == "cap"}
    audits = index(rows(DATA / "failure_audit.csv"), "case", "frame", "method")
    require(len(band) == 694 and len(failures) == 32 and failures == audits.keys(), "failures")
    require(sum(r["status"] == "ok" for r in band.values()) == 662, "old controls")
    for key in failures:
        r, a = band[key], audits[key]
        require(a["archive_sha256"] == sha(raw) and Q(r["its"]) == Q(a["replay_iterations"]) == 3000, key)
        require(Q(r["defect"]) == Q(a["replay_residual"]) > EPS and a["replay_code"] == "1", key)
        for kind in ("same_problem", "A", "B"):
            require(a[kind + "_code"] == "0" and Q(a[kind + "_max_check"]) <= EPS, key, kind)
    print("Earlier individual methods reached the cap", dict(Counter(k[0] for k in failures)))
    data = index(rows(DATA / "adaptive.csv"), "case", "frame", "policy")
    cases = {r["name"]: r for r in meta["cases"] + meta["holdout"]}
    expected = set()
    original = {r["name"] for r in meta["cases"]}
    for name, conf in cases.items():
        policies = set(meta["policies"]) if name in original else {"adaptive", "strip_mg", "one_worker"}
        if conf.get("mode") in ("layers", "diffuse"):
            policies.remove("scalar")
        expected.update((name, str(i), policy) for i in range(conf["steps"]) for policy in policies)
    require(set(data) == expected and len(data) == 578, "all attempts")
    chosen = {}
    prior = 0
    for (name, step, policy), row in data.items():
        a = data[name, step, "adaptive"]
        require(row["input_sha256"] == a["input_sha256"], "unpaired", name, step)
        require(row["suite"] == ("original" if name in original else "holdout"), "suite")
        require(row["code"] == "0" and row["status"] == "ok" and 0 <= Q(row["its"]) <= 3000, row)
        for k in ("equation_upper", "independent_equation", "independent_residual", "independent_face", "defect"):
            require(0 <= Q(row[k]) <= EPS, name, step, k)
        require(Q(row["total_ms"]) >= Q(row["certified_ms"]) >= Q(row["selected_ms"]) > 0, name, step)
        if policy != "scalar":
            low, high = map(Q, (row["signed_error_lower"], row["signed_error_upper"]))
            require(low <= high and row["sign"] == ("positive" if low > 0 else
                    "negative" if high < 0 else "undetermined"), "signed enclosure", name, step)
            require(0 <= Q(row["blended_pressure_upper"]) <= Q(row["pressure_energy_upper"]), name, step)
            require(0 <= Q(row["blended_flux_upper"]) <= Q(row["stored_flux_upper"]), name, step)
        if policy in ("scalar", "one_worker"):
            for k in ("method", "its", "state_sha256", "witness_sha256", "bins_sha256"):
                require(row[k] == a[k], name, step, k)
        if policy == "adaptive":
            chosen[name, step] = row
            if name in original:
                spec = cases[name]
                first = ("strip" if spec["contrast"] == 1 else "strip_dc"
                         if spec["storage"] * spec["contrast"] <= 0.2 else "mg"
                         if 3 * spec["w"] >= 2 * spec["n"] else "strip_lift"
                         if spec["w"] <= 6 else "strip_mg")
                old = band[name, step, first]
                require(old["status"] == "ok" and old["input_sha256"] == row["input_sha256"], name, step)
                prior += Q(old["its"])
    require(prior == 2441, "earlier first choice")
    print("Earlier first choice", prior, "iterations for the original 85 inputs")
    require(len(chosen) == 111 and sum(Q(x["its"]) for x in chosen.values()) == 2437, "selected")
    require(max(Q(x["its"]) for x in chosen.values()) == 40, "peak iterations")
    print("Adaptive method counts", dict(Counter(x["method"] for x in chosen.values())))
    blends = index(rows(DATA / "blends.csv"), "case", "frame")
    better = 0
    for key, r in blends.items():
        new = Q(r["blended"])
        endpoint = min(Q(r["face"]), Q(r["reaction"]))
        require(new == Q(chosen[key]["blended_pressure_upper"]) <= endpoint, "blend", key)
        better += new < endpoint
    require(len(blends) == 65 and better == 60, "positive storage")
    print("Improved on both endpoints", better, "of", len(blends))
    for kind in ("native", "portable"):
        replay = index(rows(DATA / (kind + ".csv")), "case", "frame")
        require(replay.keys() == chosen.keys(), kind)
        for key, r in replay.items():
            source = chosen[key]
            require(r["method"] == source["method"] and r["native_sign"] == source["sign"], key)
            require(Q(r["max_equation"]) <= EPS and r["sign"] in ("positive", "negative"), key)
            if kind == "native":
                for k in ("sign", "state_sha256", "witness_sha256", "bins_sha256", "extended_sha256"):
                    require(r[k] == source[k], kind, key, k)
        flips = sum(x["sign"] != x["native_sign"] for x in replay.values())
        require(flips == (0 if kind == "native" else 31), kind)
        print(kind, "iterations", sum(Q(x["iterations"]) for x in replay.values()), "sign changes", flips)
    return data


def sign(low, high):
    require(low <= high, "invalid interval", low, high)
    return "positive" if low > 0 else "negative" if high < 0 else "undetermined"


def witness_checks():
    controls = index(rows(DATA / "controls.csv"), "name")
    require(len(controls) == 51 and all(r["response"] for r in controls.values()), "rejection controls")
    key = "case", "frame", "method", "lift"
    before = index(rows(DATA / "certificates.csv"), *key)
    old = index(rows(DATA / "signed_work.csv"), *key)
    new = index(rows(DATA / "historical.csv"), *key)
    require(len(new) == 166 and new.keys() == old.keys() == before.keys(), "historical coverage")
    for k, b in new.items():
        a = old[k]
        require(b["match"] == "1" and b["old_sign"] == a["sign"], "historical witness", k)
        require(Q(b["energy_before"]) == Q(before[k]["pressure_energy_upper"]), "historical bound", k)
        require(max(Q(r["signed_error_lower"]) for r in (a, b)) <=
                min(Q(r["signed_error_upper"]) for r in (a, b)), "old/new interval conflict", k)
    for table in (old, new):
        for k, row in table.items():
            require(row["sign"] == sign(Q(row["signed_error_lower"]), Q(row["signed_error_upper"])), k)
        print("Historical signs", dict(Counter(r["sign"] for r in table.values())))
    for name, count in (("rational", 22), ("exact", 21)):
        table = rows(DATA / (name + ".csv"))
        require(len(table) == count, name)
        for r in table:
            require(r["sign"] == sign(Q(r["signed_error_lower"]), Q(r["signed_error_upper"])), r["case"])
            require(0 <= Q(r["exact_flux_rounded_up"]) <= Q(r.get("blended_flux_upper", r["stored_flux_upper"])),
                    "flux calibration", name, r["case"])
            require(0 <= Q(r["exact_pressure_rounded_up"]) <=
                    Q(r.get("blended_pressure_upper", r["pressure_energy_upper"])), "pressure calibration", name, r["case"])
    print("Calibration rows 22 + 21, negative controls 51")


def crosscheck(data, path):
    ref = index(rows(path), "case", "frame")
    other = index(rows(DATA / "portable.csv"), "case", "frame")
    require(ref.keys() == other.keys() and len(ref) == 111, "FFT pair coverage")
    flips, sizes, tighter = Counter(), [], [0, 0]
    transported, cells = 0, 0
    for key, r in ref.items():
        orig = data[key + ("adaptive",)]
        cells += int(orig["nx"])*int(orig["ny"])*int(orig["nz"])
        l, h, u, v, e, d = (Q(r[k]) for k in ("native_lower", "native_upper", "portable_lower", "portable_upper",
                                               "predictor_energy", "portable_minus_native"))
        a, b = sign(l, h), sign(u, v)
        require(l == Q(orig["signed_error_lower"]) and h == Q(orig["signed_error_upper"]), "original", key)
        require(e > 0 and a == orig["sign"] and b == other[key]["sign"], "FFT signs", key)
        combined = min(h, v-d) - max(l, u-d)
        require(combined >= 0, "disjoint work enclosures", key)
        tighter[0] += combined < h-l
        tighter[1] += combined < v-u
        moved = sign(l+d, h+d)
        require(moved == b or moved == "undetermined", "transported sign conflict", key)
        transported += moved == b
        flips[a, b] += 1
        if a != b:
            sizes.append(abs(d)/e)
        if key == ("wave0", "1"):
            print("wave0 #1 native, portable, predictor energy, change, relative change",
                  *(f"{float(t):.10e}" for t in (l, h, u, v, e, d, abs(d)/e)))
    require(flips == Counter({("positive", "positive"): 50, ("positive", "negative"): 14,
                             ("negative", "positive"): 17, ("negative", "negative"): 30}), "FFT changes")
    print("Paired FFT signs", dict(flips), "cells", cells)
    print("Tighter native, portable", *tighter, "transported signs resolved", transported)
    print("Relative change for flips min/median/max", *(f"{float(v):.10e}" for v in
                                                       (min(sizes), median(sizes), max(sizes))))


def timings(data):
    for suite in ("original", "holdout"):
        selected = {(c, i): r for (c, i, p), r in data.items() if p == "adaptive" and r["suite"] == suite}
        print(suite, "frames", len(selected), "iterations", sum(Q(r["its"]) for r in selected.values()),
              "signs", dict(Counter(r["sign"] for r in selected.values())))
        for name in ("equation_upper", "pressure_energy_upper", "blended_pressure_upper", "blended_flux_upper"):
            print("  ", name, max((r[name] for r in selected.values()), key=Q))
        for policy in ("mg", "strip_mg", "strip_dc", "one_worker", "scalar"):
            pairs = [(r, data[c, i, policy]) for (c, i), r in selected.items() if (c, i, policy) in data]
            if not pairs:
                continue
            points = [(Q(x["total_ms"]), Q(y["total_ms"])) for x, y in pairs]
            a, b = (sum(z) for z in zip(*points))
            wins = sum(x < y for x, y in points)
            ratio = median(y / x for x, y in points)
            pressure_ratio = sum(Q(y["selected_ms"]) for x, y in pairs) / sum(Q(x["selected_ms"]) for x, y in pairs)
            print(f"  {policy} {wins}/{len(points)}  ms={float(a):.3f},{float(b):.3f}  "
                  f"ratio={float(b/a):.5f}  median={float(ratio):.5f}  pressure={float(pressure_ratio):.5f}")
        for name in dict.fromkeys(c for c, _ in selected):
            keys = [(c, i) for c, i in selected if c == name]
            adaptive, mg = ([Q(data[c, i, k]["total_ms"]) for c, i in keys] for k in ("adaptive", "strip_mg"))
            print(f"  {name:<14} totals ratio={float(sum(mg)/sum(adaptive)):.4f}  "
                  f"medians={float(median(adaptive)):.3f},{float(median(mg)):.3f}")
    for policy in ("adaptive", "scalar", "one_worker"):
        group = [r for (c, _, k), r in data.items() if c == "wave0" and k == policy]
        fields = ("selected_ms", "generate_ms", "verify_ms", "certified_ms", "total_ms", "cpu_ms")
        print("wave0", policy, "medians", *(f"{float(median(Q(r[k]) for r in group)):.3f}" for k in fields))


def exact_tables(compare):
    for name in ("test", "volume"):
        archive = json.loads((DATA / (name + ".json")).read_text())
        def stable(v):
            if not isinstance(v, dict):
                return v
            return {k: stable(x) for k, x in v.items()
                    if not k.endswith("seconds") and k not in ("certificate", "replay", "runtime_ratio")}
        replay = json.loads((DATA / "replay" / (name + ".json")).read_text())
        require(stable(archive) == stable(replay), "archival exact replay", name)
        if compare:
            actual = json.loads((BUILD / "exact" / (name + ".json")).read_text())
            require(stable(archive) == stable(actual), "exact replay", name)
            print(name, "fresh exact report matches excluding timings")
        if name == "test":
            sch = archive["scheduled"]
            require(archive["answers"] == {"lt": 60, "eq": 91, "gt": 172}
                    and archive["cases"] == 323 and archive["rejected"] == 7
                    and archive["mutations"] == 9, "decision coverage")
            require((sch["calls"], sch["baseline_calls"]) == (1838, 2624), "probe counts")
            for record, count in ((archive, 15), (sch, 14)):
                p = record["packets"]
                require((p["count"], p["tighter"], p["mutations"], p["malformed"]) ==
                        (323, count, 6, 4), "packet coverage")
            if compare:
                root = BUILD / "exact"
                for file, digest in (("cases.in", archive["input_sha256"]),
                                     ("cases.out", archive["output_sha256"]),
                                     ("scheduled.out", sch["sha256"]),
                                     ("packets.out", archive["packets"]["sha256"]),
                                     ("scheduled-packets.out", sch["packets"]["sha256"])):
                    require(sha((root / file).read_bytes()) == digest, "exact fingerprint", file)
                if "block_seconds" in actual:
                    require((root / "block.out").read_bytes() == (root / "cases.out").read_bytes(), "block")
                decisions = {line.split()[0]: line.split() for line in (root / "scheduled.out").read_text().splitlines()}
                require(len(decisions) == 323 and sum(int(r[-1]) for r in decisions.values()) == 1838, "calls")
                for j, (answer, calls) in enumerate((("lt", "161"), ("gt", "157"))):
                    record = decisions["irrational_90_"+str(j)]
                    require((record[1], record[-1]) == (answer, calls), "close thresholds", j)
                print("Verified search, packet and high-precision decision fingerprints")
            print("Lean decisions", archive["answers"], "baseline/scheduled calls",
                  sch["baseline_calls"], sch["calls"], "block/component seconds",
                  archive["block_seconds"], archive["lean_seconds"])
            print("Verified runner replay block/component/scheduled seconds",
                  replay["block_seconds"], replay["lean_seconds"], replay["scheduled"]["seconds"])
            for key, count in sch["contacts"].items():
                require(count["calls"] <= count["cap"], "contact budget", key)
                print(key, count["baseline"], count["calls"], count["cap"])
        else:
            require(len(archive["results"]) == 15, "volume cases")
            if compare:
                for file, digest in (("volume.in", archive["input_sha256"]),
                                     ("volume.out", archive["report_sha256"])):
                    require(sha((BUILD / "exact" / file).read_bytes()) == digest, file)
            print("3D cases", len(archive["results"]), "largest", max(x["vertices"] for x in archive["results"]))
    for directory in (DATA, DATA / "replay"):
        print("Integer timing series", directory.name)
        packed(directory)


def packed(directory):
    trials = index(rows(directory / "cg_trials.csv"), "case", "parameter", "repetition", "method")
    require(len(trials) == 40 and len(rows(DATA / "cg_checks.csv")) == 96, "packed CG trials")
    require(all(r["matched"] == "1" and int(r["steps"]) <= int(r["limit"])
                for r in rows(DATA / "cg_checks.csv")), "intermediate CG iterates")
    summary = index(rows(directory / "cg_summary.csv"), "case", "parameter")
    ref = index(rows(DATA / "cg_summary.csv"), "case", "parameter")
    require(len(summary) == 5 and summary.keys() == ref.keys(), "packed CG coverage")
    for key, r in summary.items():
        for field in ("cells", "faces", "steps", "max_state_bits"):
            require(r[field] == ref[key][field], key, field)
        name, t = r["case"], r["parameter"]
        ratios, cpu, frac, packed_ms = [], [], [], []
        for n in range(1, 5):
            a, b = (trials[name, t, str(n), key] for key in ("fraction", "integer"))
            require({a["order"], b["order"]} == {"1", "2"} and a["steps"] == b["steps"] == r["steps"], name, t)
            require(min(int(v[k]) for v in (a, b) for k in ("wall_ns", "cpu_ns")) > 0, name, t, n)
            ratios.append(Q(int(a["wall_ns"]), int(b["wall_ns"])))
            cpu.append(Q(int(a["cpu_ns"]), int(b["cpu_ns"])))
            frac.append(Q(int(a["wall_ns"]), 10**6))
            packed_ms.append(Q(int(b["wall_ns"]), 10**6))
        for field, value in (("paired_wall", median(ratios)), ("min_wall", min(ratios)),
                             ("paired_cpu", median(cpu)), ("fractional_ms", median(frac)),
                             ("integer_ms", median(packed_ms))):
            require(0 <= Q(r[field]) - value < Q(1, 10**6), name, t, field)
        print("Packed CG", name, t, "median paired ratio", r["paired_wall"], "state bits", r["max_state_bits"])


def interleavings(ref, source, initial=None):
    key = index(rows(source), "seed", "case", "frame", "policy")
    seeds = [str(s) for s in range(59138, 59143)]
    require(set(key) == {(s, *pair) for s in seeds for pair in ref}, "repeat coverage")

    def aggregate(suite, policy, field, case=None):
        ratios = []
        for seed in seeds:
            pairs = []
            for (c, t, k), r in ref.items():
                if k != policy or r["suite"] != suite or (case is not None and c != case):
                    continue
                x, y = key[seed, c, t, "adaptive"], key[seed, c, t, k]
                pairs.append((Q(x[field]), Q(y[field])))
            a, b = (sum(z) for z in zip(*pairs))
            ratios.append(float(b / a))
        return ratios

    for (seed, c, t, k), row in key.items():
        require(Q(row["total_ms"]) >= Q(row["certified_ms"]) >= Q(row["selected_ms"]) > 0 and
                Q(row["cpu_ms"]) > 0, seed, c, t, k)
        if seed == seeds[0]:
            require(row["order"] == ref[c, t, k]["order"], "initial order", c, t, k)
            if initial is not None:
                for field in ("selected_ms", "certified_ms", "total_ms", "cpu_ms"):
                    require(row[field] == initial[c, t, k][field], "wrong first run", c, t, k, field)
    for seed in seeds:
        by_frame = {}
        for c, t, k in ref:
            by_frame.setdefault((c, t), []).append(int(key[seed, c, t, k]["order"]))
        require(all(sorted(v) == list(range(len(v))) for v in by_frame.values()), "interleaving", seed)
    print("Five interleavings, paired aggregate time ratios", source)
    for suite in ("original", "holdout"):
        totals = [sum(Q(key[seed, c, t, k]["total_ms"]) for (c, t, k), r in ref.items()
                      if k == "adaptive" and r["suite"] == suite) for seed in seeds]
        print(suite, "selector total ms min/median/max", *(f"{float(v):.5f}" for v in
                                                            (min(totals), median(totals), max(totals))))
        for policy in ("mg", "strip_mg", "strip_dc", "one_worker", "scalar"):
            if not any(r["suite"] == suite and k == policy for (_, _, k), r in ref.items()):
                continue
            x = aggregate(suite, policy, "total_ms")
            p = aggregate(suite, policy, "selected_ms")
            c = aggregate(suite, policy, "cpu_ms")
            print(f"{suite} {policy} median {median(x):.5f} range {min(x):.5f}–{max(x):.5f} "
                  f"pressure {median(p):.5f} CPU {median(c):.5f} wins {sum(v > 1 for v in x)}/5")
        for case in dict.fromkeys(c for (c, _, _), r in ref.items() if r["suite"] == suite):
            x = aggregate(suite, "strip_mg", "total_ms", case)
            print(f"  {case:<14} median {median(x):.5f} range {min(x):.5f}–{max(x):.5f} "
                  f"wins {sum(v > 1 for v in x)}/5")


def projections(fresh):
    saved = rows(DATA / "replay/projection.csv")
    if fresh:
        require(rows(fresh) == saved, "projection controls")
    require(len(saved) == 5 and len(index(saved, "model")) == 5, "five projection cases")
    totals = tuple(sum(int(r[k]) for r in saved) for k in
                   ("columns", "failures_without_left_projection", "trial_fields", "failures_without_final_projection"))
    require(totals == (320, 192, 35, 21), "projection counts", totals)
    print("Projected identities, omitted-projector failures, trial fields, incorrect unprojected residuals", *totals)


def sweeps(compare):
    baseline = None
    for name, count in (("two", 84), ("sweep", 36), ("sweep_control", 36)):
        table = rows(DATA / "replay" / (name + ".csv"))
        require(len(table) == count, "sweep length", name)
        if compare:
            require(table == rows(BUILD / "bounds" / (name + ".csv")), "sweep replay", name)
        for r in table:
            require(Q(r["lower"]) <= Q(r["maximum"]) <= Q(r["upper"]) <= Q(r["bracket"]), name)
            require(Q(r["width"]) <= Q(r["original_width"]), name, "width")
            require(r["sign"] == "unresolved" or
                    (r["sign"] == "positive" and Q(r["lower"]) > 0) or
                    (r["sign"] == "negative" and Q(r["upper"]) < 0), name, "strict sign")
        if name != "two":
            by_problem = index(table, "case", "cap", "change")
            comparison = {k: (r["known_arg"], r["maximum"]) for k, r in by_problem.items()}
            if baseline is None:
                baseline = comparison
            require(comparison == baseline, "sign-flipped reference")
            for cap in ("1", "4", "full"):
                subset = [r for r in table if r["cap"] == (r["cells"] if cap == "full" else cap)]
                require(len(subset) == 12, cap)
                print(name, "CG cap", cap, "resolved", sum(r["sign"] != "unresolved" for r in subset), "/ 12")
        else:
            print("Two-cell problems", dict(Counter(r["sign"] for r in table)))


def bounds(compare):
    saved = rows(DATA / "bounds.csv")
    if compare:
        require(rows(BUILD / "bounds/summary.csv") == saved, "recomputed pressure bounds")
    selected = index(saved, "group")
    for name, count in (("adaptive", 111), ("benchmark", 578), ("historical", 166),
                        ("rational", 22), ("band", 21)):
        r = selected[name,]
        require(int(r["n"]) == int(r["improved"]) == int(r["beyond_rounding"]) == count, name)
        if name in ("rational", "band"):
            require(int(r["above_ref"]) == count, "exact calibrations", name)
        print("Bound ratios", name, r["median_ratio"], r["best_ratio"])


def verify_grid(run):
    for name in ("replay/native", "replay/portable", "replay/blends", "replay/historical", "validation/rational"):
        require(rows(run / (name+".csv")) == rows(DATA / (Path(name).name+".csv")), name)
    a = index(rows(run / "validation/controls.csv"), "name")
    b = index(rows(DATA / "controls.csv"), "name")
    require(a.keys() == b.keys(), "negative controls")
    for k in a:
        if k == ("first-iteration nonconvergence",):
            for token in ("pressure solve failed", "'its': np.float64(1.0)", "'code': 1"):
                require(token in a[k]["response"] and token in b[k]["response"], "cap rejection", token)
        else:
            require(a[k] == b[k], k)
    old = rows(DATA / "failure_audit.csv")
    new = rows(run / "audit/failure_audit.csv")
    require(len(new) == len(old), "failure coverage")
    for a, b in zip(old, new):
        for k in a:
            if not k.endswith("_ms"):
                require(a[k] == b[k], "failure controls", k)
    files = json.loads((run / "manifest.json").read_text())
    require(len(files) == 54, "manifest coverage")
    for name, digest in files.items():
        path = (run.parent / name).resolve()
        require(run.parent in path.parents and sha(path.read_bytes()) == digest, "run file", name)
    evidence = []
    for name in ("tests", "sanitizer", "verify"):
        lines = (run / "validation" / (name + ".log")).read_text().splitlines()
        evidence.append("[" + name + ".log]")
        if name != "sanitizer":
            while lines and "-std=c++17" in lines[0].split():
                lines.pop(0)
        evidence.extend(lines)
    require(evidence == (DATA / "replay/validation.txt").read_text().splitlines(), "validation transcripts")
    print("Validation, control, historical and replay records match. Verified", len(files), "file hashes.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--grid", type=Path, metavar="RUN")
    ap.add_argument("--exact", action="store_true")
    ap.add_argument("--crosscheck", type=Path, metavar="CSV")
    ap.add_argument("--projection", type=Path, metavar="CSV")
    ap.add_argument("--bounds", action="store_true", help="compare the offline bound recomputation")
    ap.add_argument("--sweep", action="store_true", help="compare the finite-budget pilot runs")
    ap.add_argument("--cg", action="store_true", help="check and report the local packed-CG runs")
    ap.add_argument("--times", type=Path, metavar="CSV", help="report a further five interleavings")
    args = ap.parse_args()
    archived = pressure()
    witness_checks()
    projections(args.projection)
    bounds(args.bounds)
    sweeps(args.sweep)
    crosscheck(archived, DATA / "replay/crosscheck.csv")
    print("Archived timings")
    timings(archived)
    exact_tables(args.exact)
    if args.cg:
        require(rows(BUILD / "bounds/cg_checks.csv") == rows(DATA / "cg_checks.csv"), "CG iterates")
        print("Fresh integer timings")
        packed(BUILD / "bounds")
    interleavings(archived, DATA / "replay/times.csv")
    if args.crosscheck:
        require(rows(args.crosscheck) == rows(DATA / "replay/crosscheck.csv"), "crosscheck changed")
        print("Fresh differences agree exactly with the archived crosscheck")
    new = None
    if args.grid:
        new = index(rows(args.grid / "benchmark/pressure.csv"), "case", "frame", "policy")
        require(new.keys() == archived.keys(), "grid coverage")
        for key, a in archived.items():
            for field in a:
                if not field.endswith("_ms"):
                    require(new[key][field] == a[field], "native replay", key, field)
        verify_grid(args.grid.resolve())
        print("Fresh timings, after matching all numerical fields")
        timings(new)
    if args.times:
        interleavings(archived, args.times, initial=new)


if __name__ == "__main__":
    main()
