# Local solver interface

Each Python module exports a JSON-serializable `SPEC` (no heavy top level imports) and a function `solve(p, folder, progress)`. The driver passes validated SI parameters p as a dict, an empty pathlib.Path folder, and a callable `progress(fraction, short_message)`. Use simple finite Python numbers in outputs. Raise ValueError with an actionable Japanese message for outside-domain inputs, and RuntimeError for nonconvergence. No UI, networking or shell evaluation. Generate only within folder. Use `build/runtime/bin/python` to test.

```python
SPEC = {
    "id": "example",
    "title": "例",
    "subtitle": "定常・二次元",
    "description": "この計算で何を測るか",
    "parameters": [
        # key, label, unit, default, min, max, step, group
        ["speed", "入口速度", "m/s", 0.2, 0.01, 1.0, 0.01, "流体"],
        ["nx", "セル数", "", 240, 40, 800, 1, "格子"],
        # select string: replace min with {value: label}, max and step with None
        [
            "shape",
            "形状",
            "",
            "circle",
            {"circle": "円柱", "none": "なし"},
            None,
            None,
            "形状",
        ],
    ],
    "presets": [{"name": "例題名", "values": {"speed": 0.2}}],
    "refine": "nx",  # mesh parameter increasing with resolution
    "primary": "dp",  # metric id for mesh study
    "default_field": "pressure",
}


def solve(p, folder, progress):
    import numpy as np

    # Axes x,y,z in metres strictly ascending, length >= 2 for x,y.
    # Place a 1D result in a 2-row display band and flag dim=1 in return.
    # arrays fields.shape == (len(y),len(x)) or (len(z),len(y),len(x)).
    # Use NaN for masks in field arrays. All metadata and axis values finite.
    np.savez(folder / "fields.npz", x=x, y=y, pressure=pressure, ux=u, uy=v)
    return {
        "dim": 2,
        "method": "非圧縮定常流",
        "scope": "適用範囲を具体的に記す",
        # key, Japanese label, unit, value
        "metrics": [["dp", "圧力差", "Pa", float(dp)]],
        # key, label, unit (positive or signed scalar field)
        "fields": [
            ["pressure", "圧力", "Pa"],
            ["ux", "速度 x", "m/s"],
            ["uy", "速度 y", "m/s"],
        ],
        # label, value, operator <= or >=, limit, unit
        "checks": [["質量不釣合い", float(err), "<=", 0.001, "%"]],
        "notes": ["検査の意味や限界を記す"],
        # optional time series or profiles, finite numbers, 2..4000 rows
        "curves": [
            {
                "title": "圧力分布",
                "x": "距離 (m)",
                "y": "圧力 (Pa)",
                "data": [[0, 1], [1, 0]],
            }
        ],
    }
```

Use `pressure`, `temperature`, `density`, `speed`, `mach`, `depth`, `ux`, `uy`, `uz` for standard fields. Mesh-specific artifacts may include VTK, VTU, CSV or JSON. Filenames are ASCII. Do not modify source or compile into the solver directory on execution. Build native helpers into `build/` through the [Makefile](../Makefile). Record runtime dependencies in [requirements.txt](../requirements.txt). The [case driver](../project.py) records the solver sources and file hashes. Add replay checks there for each new certificate.
