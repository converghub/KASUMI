"""Optional numerical retries for a failed ideal-gas shock calculation."""

from . import shock


def candidates(p):
    """Yield independent overrides for the original input, cheapest first.

    A new MUSCL solve can reduce the diffusion of a first-order flux without
    increasing the grid. It is a separate calculation from the Rusanov run.
    Further attempts halve the mesh spacing up to the solver's grid limits.
    """
    base = shock.validate(p)
    n = base["nx"]
    limit = 320 if base["case"] == "vortex" else 1024
    scheme = {"scheme": "muscl"} if base["scheme"] == "rusanov" else {}
    if scheme:
        yield scheme.copy()
    while n < limit:
        n = min(2 * n, limit)
        yield scheme | {"nx": n}
