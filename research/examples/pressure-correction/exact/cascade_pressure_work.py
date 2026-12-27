"""Re-evaluate the stored-face bounds of WP 11 using exact fractions.

Input is the existing CSV evidence, so this pass tests the derived estimates
and their optimizer. It does not repeat the CFD solver or revalidate its arrays.
No float operations are used in certificate comparisons or CSV generation.
"""
from csv import DictReader, DictWriter
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent
OUT = ROOT.parents[2] / "build" / "pressure-correction" / "bounds"
ITERATIONS = 80
DIGITS = 48
INPUT_ULP = Q(1, 10**28)


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def ceil_text(x, places=DIGITS, *, down=False):
    x = Q(x)
    scale = 10**places
    j = x.numerator * scale // x.denominator
    if not down and Q(j, scale) < x:
        j += 1
    whole, tail = divmod(abs(j), scale)
    return ("-" if j < 0 else "") + f"{whole}.{tail:0{places}d}"


def root_up(x, places=DIGITS):
    x = Q(x)
    require(x >= 0, "negative radicand", x)
    scale = 10**places
    n = x.numerator * scale**2
    k = isqrt(n // x.denominator)
    return Q(k + (k*k*x.denominator < n), scale)


@dataclass(frozen=True)
class Quadratic:
    u: Q
    v: Q
    c: Q

    def __call__(self, b):
        return (1-b)*self.u + b*self.v - b*(1-b)*self.c

    def argmin(self):
        if self.c <= 0:
            return Q(int(self.v < self.u))
        return min(Q(1), max(Q(0), (self.u+self.c-self.v)/(2*self.c)))


def probe(p, h, target):
    """Exact trial of target <= min_b sqrt(p(b)) + (1-b)h on [0,1]."""
    require(h >= 0 and target >= 0)
    start = max(Q(0), 1-target/h) if h else Q(0)

    def difference(b):
        return p(b) - (target-(1-b)*h)**2

    q = Quadratic(difference(start), difference(1), (p.c-h*h)*(1-start)**2)
    z = q.argmin()
    b = start + (1-start)*z
    val = q(z)
    require(start <= b <= 1 and difference(b) == val and
            val <= min(q.u, q.v) and target >= (1-b)*h, "probe", b)
    return val >= 0, b


def optimum(p, h, cap, count=ITERATIONS):
    """Enclose the minimum and retain the feasible coefficient for the upper end."""
    require(h >= 0 and cap >= 0 and p.v <= cap*cap and p(p.argmin()) >= 0,
            "initial bracket", p, h, cap)
    low, high, b = Q(0), cap, Q(1)
    for _ in range(count):
        target = (low+high)/2
        safe, witness = probe(p, h, target)
        if safe:
            low = target
        else:
            high, b = target, witness
    require(0 <= b <= 1 and high-low == cap/2**count and
            high >= (1-b)*h and p(b) <= (high-(1-b)*h)**2 and
            probe(p, h, low)[0], "final bracket", b)
    return low, high, b


def estimates(row):
    h, t, d, e, g, old, b = map(Q, [row[k] for k in (
        "h_norm_upper", "t_norm_upper", "d_norm_upper", "pressure_energy_upper",
        "blended_pressure_upper", "blended_flux_upper", "beta")])
    require(min(h, t, d, e, g, old) >= 0 and 0 <= b <= 1, "negative bound or bad beta")
    same = (d+(1-b)*h+g)/2
    direct = d*d + h*h + t*t/2
    blend = row["reaction_upper"] != ""
    require(blend == bool(row["separation2_lower"]), "missing endpoint")
    if blend:
        v = Q(row["reaction_upper"])
        c = Q(row["separation2_lower"])
        require(c >= 0 and v >= 0)
        p = Quadratic(e*e, v*v, c)
        a = p.argmin()
        require(0 <= p(a) <= min(p.u, p.v) and
                ((p(a) < min(p.u, p.v)) == (abs(p.u-p.v) < p.c)),
                "pressure minimum")
        lo, hi, b1 = optimum(p, h, v)
        lo, hi = (lo+d)/2, (hi+d)/2
        # The upper coefficient h*h is used on (1-b)^2 throughout.
        # The separation of the storage terms is >= max(0, c-h*h).
        y = Quadratic(direct, (d*d+v*v)/2, h*h+max(Q(0), c-h*h)/2)
        b2 = y.argmin()
        require(0 <= y(b2) <= min(y.u, y.v), "second minimum")
        split = root_up(y(b2))
    else:
        require(b == 0, "unreported blend")
        b1 = b2 = Q(0)
        lo = hi = same
        split = root_up(direct)
    candidates = dict(old=old, same=same, probe=hi, split=split)
    method = min(candidates, key=candidates.get)
    new = candidates[method]
    require(0 <= new <= old)
    accurate = ""
    if "exact_flux_rounded_up" in row:
        exact = Q(row["exact_flux_rounded_up"])
        require(Q(ceil_text(new, 28)) >= exact, "below reference", row["case"])
        accurate = "above" if new >= exact else "overlapping"
    return dict(
        case=row["case"], frame=row.get("frame", ""), policy=row.get("policy", ""),
        method=row.get("method", ""), lift=row.get("lift", row.get("mode", "")),
        weights=int(blend), beta_pressure=str(b), beta_probe=str(b1), beta_split=str(b2),
        old=ceil_text(old), same=ceil_text(same), probe=ceil_text(hi),
        probe_lower=ceil_text(lo, down=True), split=ceil_text(split),
        new=ceil_text(new), chosen=method, reference_check=accurate)


def sources():
    files = {}

    def read(rel):
        name = "adaptive.csv" if rel == "adaptive/benchmark/pressure.csv" else Path(rel).name
        path = ROOT.parent / "data" / name
        files[rel] = sha256(path.read_bytes()).hexdigest()
        with path.open(encoding="utf-8", newline="") as stream:
            return list(DictReader(stream))

    data = read("adaptive/benchmark/pressure.csv")
    require(data and all(r["status"] == "ok" for r in data), "solver status")
    adaptive = [r for r in data if r["policy"] == "adaptive"]
    old_rows = read("band/certificates.csv")
    old_key = ("case", "frame", "method", "lift")

    def key(row):
        return tuple(row[k] for k in old_key)

    earlier = {key(r): r for r in old_rows}
    require(len(earlier) == len(old_rows), "ambiguous historical row")
    replay = []
    for r in read("adaptive/replay/historical.csv"):
        old = earlier.pop(key(r))
        require(r["match"] == "1" and Q(old["pressure_energy_upper"]) == Q(r["energy_before"]),
                "inconsistent replay")
        replay.append({**old, **r})
    require(not earlier, "missing replay")
    reference = read("adaptive/validation/rational.csv")
    band = read("band/exact.csv")
    for r in band + [v for v in data if v["policy"] == "scalar"]:
        require(not any(r.get(k) for k in ("beta", "blended_flux_upper", "blended_pressure_upper",
                                            "reaction_upper", "separation2_lower")))
        r.update(beta="0", blended_pressure_upper=r["pressure_energy_upper"],
                 blended_flux_upper=r["stored_flux_upper"], reaction_upper="",
                 separation2_lower="")
    sets = dict(benchmark=data, historical=replay, rational=reference, band=band)
    require((len(data), len(adaptive), len(replay), len(reference), len(band))
            == (578, 111, 166, 22, 21), "evidence changed")
    return sets, files


def write(name, rows):
    with (OUT / (name+".csv")).open("w", encoding="utf-8", newline="") as stream:
        writer = DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def summarize(label, rows):
    require(rows)
    caps = [(Q(r["old"]), Q(r["new"])) for r in rows]
    ratios = [new/old if old else Q(1) for old, new in caps]
    best = rows[ratios.index(min(ratios))]
    return dict(
        group=label, n=len(rows), active=sum(r["weights"] for r in rows),
        improved=sum(new < old for old, new in caps),
        beyond_rounding=sum(old-new > 2*INPUT_ULP for old, new in caps),
        same_better=sum(Q(r["same"]) < Q(r["old"]) for r in rows),
        probe_better=sum(Q(r["probe"]) < min(Q(r["same"]), Q(r["old"])) for r in rows),
        split_better=sum(Q(r["split"]) < min(Q(r["probe"]), Q(r["same"]), Q(r["old"]))
                         for r in rows),
        above_ref=sum(r["reference_check"] == "above" for r in rows),
        median_ratio=ceil_text(median(ratios), 14), best_ratio=ceil_text(min(ratios), 14),
        best_case=best["case"], best_frame=best["frame"], best_method=best["method"])


def main():
    sets, files = sources()
    OUT.mkdir(exist_ok=True, parents=True)
    summaries = []
    for name, entries in sets.items():
        rows = [dict(index=i, **estimates(r)) for i, r in enumerate(entries, start=1)]
        write(name, rows)
        summaries.append(summarize(name, rows))
        if name == "benchmark":
            chosen = [r for r in rows if r["policy"] == "adaptive"]
            summaries.append(summarize("adaptive", chosen))
            summaries.append(summarize("adaptive_positive", [r for r in chosen if r["weights"]]))
            summaries.append(summarize("adaptive_other", [r for r in chosen if not r["weights"]]))
    write("summary", summaries)
    write("inputs", [dict(source=k, sha256=v) for k, v in files.items()])
    print((OUT / "summary.csv").read_text(), end="")


if __name__ == "__main__":
    main()
