"""Boundary recovery for a fixed oriented Film stack and observation window.

The two exterior readings are outward currents of ONE constituent at
x = depth/2, z = 1/2, r = 1, at t = start < 0 and t = 0 respectively.
The seam reading is instead the one-sided current INTO the chosen strip
at r = 0 and t = start. All three are divided by the initial liquid
density. The fourth input is Hybrid.reading over the entire window,
including the signed discretization errors, in the original energy units.

See ImpactBoundary{Probe,Identify,Recover,Sensitivity}.lean. Their real
identities are evaluated here with outward intervals, outside Lean.
"""

from dataclasses import dataclass
from math import isfinite

from .impact_core import (
    ONE,
    ZERO,
    attenuate,
    budget,
    discretize,
    positive,
    value,
    working_bits,
)
from .impact_interval import I, precision


@dataclass(frozen=True, slots=True)
class Calibration:
    """Known offsets and unit response coefficients, independent of Film.Setup."""

    bits: int
    decay: I
    contrast: I
    mass_time: I
    shock: I
    space: I
    drag: I
    time: I
    iteration: I
    stopped_drag: I


def _number(x):
    # As with project inputs, floats denote their saved decimal spelling.
    # Do not parse arbitrary strings or convert unbounded decimal exponents.
    if isinstance(x, I):
        return x
    if type(x) is float and isfinite(x):
        return value(x)
    return I(x)


def calibrate(p, r):
    """Use a validated Run and ONLY the known resolution and registration.

    The unit run reuses the same band and clock implementations as the
    forward evaluator. Drag, time and iteration scale with W². Shock,
    space and active mass-time do not depend on any Film.Setup parameter.
    No heat or error from the unknown run is an input to this calculation.
    """
    unit = dict.fromkeys(("drift", "nu", "shear", "slip", "rate", "damping"), ONE)
    for k in ("bands", "steps"):
        n = _number(p[k])
        if n.lo != n.hi or n.lo.denominator != 1 or n.lo < 1:
            raise ValueError("分割数と細分率は正の整数で指定してください。")
        unit[k] = int(n.lo)
    for k in ("front_start", "front_end"):
        f = _number(p[k])
        if f.width or f.lo < 0 or f.hi > 1:
            raise ValueError(
                "波面のセル内位置は 0 以上 1 以下の一点で指定してください。"
            )
        unit[k] = f
    bits = working_bits(r.bits)
    with precision(bits):
        decay = attenuate(-2 * r.start)
        contrast = positive(1 - decay, "外壁の二時刻の減衰差")
        base = budget(unit, r)
        clock = discretize(unit, r, base)
        return Calibration(
            bits,
            decay,
            contrast,
            base["mass_time"],
            base["shock"],
            clock["space"],
            base["drag"],
            clock["time"],
            clock["iteration"],
            clock["stopped_drag"],
        )


def recover(
    calibration,
    *,
    first,
    second,
    seam=None,
    reading=None,
    noise=ZERO,
    reading_noise=ZERO,
):
    """Decode observations without access to the hidden film parameters.

    Pass I, int, Fraction or finite float. Each flux may independently
    deviate by at most noise. The total may deviate by reading_noise.
    Without a seam only the combined liquid heat is identifiable: each
    strictly positive split is possible at an exact feasible combined
    value (exterior_vectors). Without a total the solid heat is omitted.
    Unidentified entries are absent from all three numerical maps.

    estimate encloses the nominal affine decode, radius the sharp real
    componentwise measurement error (sensor_certificate), and bounds
    also covers numerical enclosure widths. No clipping is performed.
    positive certifies the required positive signs for EVERY allowed
    perturbation. inconsistent excludes the model by a necessary sign.
    unresolved asserts neither existence nor impossibility.
    """
    first, second = _number(first), _number(second)
    noise, reading_noise = _number(noise), _number(reading_noise)
    if noise.lo < 0 or reading_noise.lo < 0:
        raise ValueError("測定誤差の上限は非負で指定してください。")
    if reading is None and reading_noise != ZERO:
        raise ValueError("全量の誤差を指定するには全量の読みが必要です。")
    c = calibration
    estimate, radius, bounds = {}, {}, {}

    def save(key, center, error=ZERO):
        estimate[key] = center
        radius[key] = error
        bounds[key] = center + I(-error.hi, error.hi)

    with precision(c.bits):
        a, k, h = c.decay, c.contrast, 4 * c.mass_time
        square = (first - second) / k
        square_error = 2 * noise / k
        # first - square, factored to preserve the tiny first gain at
        # long lead times. h is 4 * massTime, including fan exclusion.
        combined = h * (second - a * first) / k
        combined_error = h * (1 + a) * noise / k
        save("drift_square", square, square_error)
        save("combined", combined, combined_error)
        save("shock", c.shock)
        save("space", c.space)
        for key, factor in (
            ("drag", c.drag),
            ("time", c.time),
            ("iteration", c.iteration),
        ):
            save(key, factor * square, abs(factor) * square_error)
        if seam is not None:
            seam = _number(seam)
            save("slip", h * seam, h * noise)
            save("viscous", combined - h * seam, combined_error + h * noise)
        if reading is not None:
            reading = _number(reading)
            # drag + time + iteration = stopped_drag, per unit W².
            # Combine the shared gains BEFORE taking absolute values:
            # in particular the two seam contributions cancel exactly.
            z = c.stopped_drag
            gain = (abs(a * h - z) + abs(z - h)) / k
            save(
                "solid",
                reading - c.shock - c.space - z * square - combined,
                gain * noise + reading_noise,
            )

        required = {
            k: v for k, v in bounds.items() if k not in ("space", "time", "iteration")
        }
        # Keep direct joint necessities even if correlated interval
        # estimates of square and combined cannot decide them.
        flux_error = I(-noise.hi, noise.hi)
        required["first"] = first + flux_error
        required["second"] = second + flux_error
        if seam is not None:
            required["second_minus_seam"] = required["second"] - seam + flux_error
        if reading is not None:
            required["net"] = (
                reading - c.shock - c.space + I(-reading_noise.hi, reading_noise.hi)
            )
        impossible = [k for k, v in required.items() if v.hi <= 0]
        uncertain = [k for k, v in required.items() if v.lo <= 0 < v.hi]
    status = "unresolved" if uncertain else "positive"
    return {
        "first": first,
        "second": second,
        "seam": seam,
        "reading": reading,
        "noise": noise,
        "reading_noise": reading_noise,
        "contrast": c.contrast,
        "estimate": estimate,
        "radius": radius,
        "bounds": bounds,
        "status": "inconsistent" if impossible else status,
        "impossible": impossible,
        "uncertain": uncertain,
    }


def sensors(p, r, q):
    """Synthetic samples_eq experiment, without added noise in the total.

    Film and drift clocks start together. Use nominal material and
    impact data even if the separate pressure experiment has manual
    readings. Noise describes a box around the nominal samples, with
    no random draw. Only the scalar Hybrid.reading is taken from q.
    """
    calibration = calibrate(p, r)
    square = p["drift"] ** 2
    fluid = p["nu"] * p["shear"] ** 2
    seam = p["nu"] * p["shear"] * p["slip"]
    return recover(
        calibration,
        first=square + fluid + seam,
        second=calibration.decay * square + fluid + seam,
        seam=seam,
        reading=q["measured"],
        noise=p.get("sensor_noise", ZERO),
    )
