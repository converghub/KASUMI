"""Build the offline Crown Air cross-section viewer from measured CSV profiles."""
import csv
import sys
import hashlib
import io
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = (Path(sys.argv[1]) if __name__ == "__main__" and len(sys.argv)>1 else HERE / "data") / "profiles.csv"
TARGET = HERE / "build" / "Kasumi-Crown-Air.html"
CASES = ("coupled", "constant_rho", "rigid", "isothermal")
FIELDS = "case frame t_us r_um h_um upper_um lower_um gauge_kPa rho_ratio T_K u_ms".split()
SAMPLES = 101


def parse(source):
    """Validate cell locations, physical quantities, and common sampling across cases."""
    frames = {case: [[] for _ in range(SAMPLES)] for case in CASES}
    rows = csv.DictReader(io.StringIO(source.decode("utf-8-sig")))
    if rows.fieldnames != FIELDS:
        raise ValueError(f"Expected header {FIELDS}, got {rows.fieldnames}")
    for row in rows:
        case, frame = row["case"], int(row["frame"])
        if case not in frames or not 0 <= frame < SAMPLES or None in row:
            raise ValueError(f"Unexpected profile on row {rows.line_num}")
        omit_temp = case == "constant_rho"
        if omit_temp != (row["T_K"] == ""):
            raise ValueError(f"Unexpected temperature field on row {rows.line_num}")
        values = [float(row[name]) if name != "T_K" or not omit_temp else None for name in FIELDS[2:]]
        t, r, h, upper, lower, _, rho, temp, _ = values
        if (not all(map(math.isfinite, (v for v in values if v is not None))) or t > 0 or r < 0
                or min(h, rho) <= 0 or (temp is not None and temp <= 0)
                or (omit_temp and rho != 1)
                or not math.isclose(h, upper - lower, rel_tol=2e-6, abs_tol=2e-6)):
            raise ValueError(f"Inconsistent physical values on row {rows.line_num}")
        frames[case][frame].append(values)

    radius = [point[1] for point in frames[CASES[0]][0]]
    if len(radius) < 2 or any(a >= b for a, b in zip(radius, radius[1:])):
        raise ValueError("Radius samples must be strictly increasing")
    times, profiles = [], []
    for case, series in frames.items():
        selected = []
        for i, frame in enumerate(series):
            if [point[1] for point in frame] != radius:
                raise ValueError(f"Missing or mismatched radii in {case}, frame {i}")
            if case == CASES[0]:
                times.append(frame[0][0])
            if any(not math.isclose(point[0], times[i], rel_tol=1e-10, abs_tol=1e-10)
                   for point in frame):
                raise ValueError(f"Inconsistent times in {case}, frame {i}")
            selected.append([point[2:] for point in frame])
        profiles.append(selected)
    if any(a >= b for a, b in zip(times, times[1:])):
        raise ValueError("Times must be strictly increasing")
    return dict(r=radius, t=times, profiles=profiles, sha=hashlib.sha256(source).hexdigest())


def main():
    data = parse(SOURCE.read_bytes())
    template = (HERE / "view.html.in").read_text(encoding="utf-8")
    marker = "@@PROFILES@@"
    if template.count(marker) != 1:
        raise ValueError("Unexpected number of profile placeholders")
    packed = json.dumps(data, allow_nan=False, separators=(",", ":"))
    if json.loads(packed) != data:
        raise ValueError("Profile round trip failed")
    html = template.replace(marker, packed)
    TARGET.parent.mkdir(exist_ok=True)
    TARGET.write_text(html, encoding="utf-8")
    print(f"{TARGET.name} | {len(CASES)} cases x {len(data['t'])} frames x "
          f"{len(data['r'])} radii | profiles.csv SHA-256 {data['sha']}")
    for case, series in zip(CASES, data["profiles"]):
        print(f"{case} | final h_min (um) {min(p[0] for p in series[-1]):.9g} "
              f"| final p_max (kPa gauge) {max(p[3] for p in series[-1]):.9g}")


if __name__ == "__main__":
    main()
