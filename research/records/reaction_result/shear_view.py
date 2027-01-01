"""Build the offline inspection page from the two archived numerical records."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def extract():
    saved = json.loads((ROOT / "antiplane.json").read_text())
    lines = (ROOT / "antiplane.vtk").read_text().splitlines()

    def section(prefix):
        header = next(s for s in lines if s.startswith(prefix + " "))
        return lines.index(header) + 1, int(header.split()[1])

    def field(key):
        return float(lines[lines.index(key + " 1 1 double") + 1])

    def numbers(start, count):
        return [list(map(float, line.split())) for line in lines[start : start + count]]

    i, count = section("POINTS")
    points = numbers(i, count)
    j, n = section("CELLS")
    cells = [list(map(int, line.split())) for line in lines[j : j + n]]
    if any(row[0] != 8 or len(row) != 9 for row in cells):
        raise ValueError("Expected hexahedra")
    # Each plane is a translated unit square. Keep the first corner of
    # both faces, including the two different shifts at the slip plane.
    faces = [[points[c[1]][:2], points[c[5]][:2]] for c in cells]
    arrays = {}
    for key in (
        "label_X",
        "vorticity_z",
        "shear_stress",
        "drag_rate",
        "fluid_relax_rate",
        "solid_relax_rate",
        "vorticity_interp_upper",
        "stress_interp_upper",
        "each_volume_rate_interp_upper",
        "velocity_y_interp_upper",
    ):
        start = lines.index(f"SCALARS {key} double 1") + 2
        arrays[key] = list(map(float, lines[start : start + n]))
    start = lines.index("VECTORS velocity double") + 1
    arrays["velocity"] = [v[1] for v in numbers(start, n)]
    if (
        field("time") != 1 / 16
        or field("pulse_cells") != saved["cells"]
        or saved["cells"] != 128
    ):
        raise ValueError("Snapshot mismatch")
    return {
        "faces": faces,
        "fields": arrays,
        "shock": field("water_shock_x"),
        "surface": field("surface_x"),
        "slip": field("slip_x"),
        "front": field("solid_front_x"),
        "direct": saved["direct"]["refinement"],
        "bounds": saved["error_bounds"],
        "diff": saved["direct_minus_split"],
    }


def page():
    data = json.dumps(extract(), separators=(",", ":"), allow_nan=False)
    return (
        (ROOT / "shear_view.html.in")
        .read_text()
        .replace("__RECORDS__", data.replace("<", r"\u003c"))
    )


if __name__ == "__main__":
    print(page(), end="")
