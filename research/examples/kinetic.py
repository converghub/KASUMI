"""WP 44. Evaluate the polynomial box query in exact rational arithmetic."""
import argparse
from fractions import Fraction as Q
import json
from math import factorial


RADIUS = Q(1, 23000000)


def polynomials(t):
    """Return the two alternating Taylor polynomials of degrees ten and eleven."""
    shift = sum((-1)**(k+1) * t**(2*k) / factorial(2*k) for k in range(1, 6))
    speed = sum((-1)**k * t**(2*k+1) / factorial(2*k+1) for k in range(6))
    return shift, speed


def query(t, x, y, z):
    """Classify a fixed spatial point. Only report a velocity on certified matter."""
    if any(type(a) not in (int, Q) for a in (t, x, y, z)):
        raise TypeError("use integer or Fraction coordinates")
    t, x, y, z = map(Q, (t, x, y, z))
    if not 0 <= t <= 1:
        raise ValueError("time must be in [0,1]")
    shift, speed = polynomials(t)
    shear = min(Q(1), max(Q(-1), z)) / 2
    label = (x - shift, y - t * shear, z)
    distance = max(abs(label[0] + 1), abs(label[1]), abs(label[2]))
    if distance + RADIUS <= 1:
        phase = "inside"
    elif distance > 1 + RADIUS:
        phase = "outside"
    else:
        phase = "undetermined"
    return {
        "time": t,
        "point": (x, y, z),
        "support": phase,
        "inverseLabelEstimate": label,
        "velocityEstimate": (speed, shear, Q(0)) if phase == "inside" else None,
        "accelerationEstimate": 1 - shift,
        "maxNormErrorBound": RADIUS,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for coord in ("t", "x", "y", "z"):
        parser.add_argument(coord, help="integer, fraction or finite decimal")
    args = parser.parse_args()
    try:
        result = query(*(Q(a) for a in (args.t, args.x, args.y, args.z)))
        output = json.dumps(result, default=str, indent=2)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(output)


if __name__ == "__main__":
    main()
