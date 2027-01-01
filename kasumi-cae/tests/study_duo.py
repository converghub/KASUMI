"""Generate the four independently checked material forecasts for the browser."""

import io
import json
from math import ceil, floor

from solvers import duo, duo_precision
from tests.check_duo_precision import verify


def case(alpha):
    stream = io.StringIO()
    base = duo.run(panels=1024 if alpha == 4 else 512, alpha=alpha, trace=stream)
    trace = stream.getvalue().encode("ascii")
    fine = duo_precision.refine(base, trace)
    accel = verify(base, trace, fine)
    for f in fine["frames"][1:]:
        smallest = min(f[k][0] for k in duo.KEYS[4:9])
        if 2 * max(map(abs, f["balance"])) >= smallest:
            raise ValueError(f"insufficient resolution for alpha={alpha}")
    # Only observations are published. The two CLI runs regenerate both
    # full witnesses from settings here. The original panel digest is retained.
    del fine["endpoints"]
    fine["acceleration"] = [[floor(l * duo.ONE), ceil(u * duo.ONE)] for l, u in accel]
    fine["coarse"] = base["frames"][-1]
    return fine


if __name__ == "__main__":
    print(
        json.dumps(
            [case(a) for a in (0, 1, 4, 5)], separators=(",", ":"), sort_keys=True
        )
    )
