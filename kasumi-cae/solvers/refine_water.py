"""Optional retries without changing the tank, probes or output times."""

from . import water


def candidates(p):
    """Refine the grid first, then the time integration at fixed output times.

    A dry radial release spreads a finite volume over an area growing as
    radius squared. Use the finest available bottom layer for this thin film.
    Other shapes first try halving the nominal cell width. At the grid limit
    use the full internal time resolution, keeping the same recorded samples.
    """
    base = water.validate(p)
    mesh, last = base["mesh"], len(water._GRID)
    radial = base["mode"] == "cylinder" and base["depth"] == 0
    while mesh < last:
        # The two supported sequences are 32, 64, 128 and 48, 96, 192.
        target = last if radial else min(mesh + 2, last)
        # Mass per liquid cell and the explicit viscosity limit can make
        # a finer grid inadmissible. Never change body sizes or viscosity.
        while target > mesh:
            try:
                water.validate(base | {"mesh": target})
            except ValueError:
                target -= 1
            else:
                break
        if target == mesh:
            break
        mesh = target
        yield {"mesh": mesh}
    if base["mode"] == "still" and not base["count"]:
        return
    if base["substeps"] < water._SUBSTEPS[-1]:
        finer = {"mesh": mesh} if mesh != base["mesh"] else {}
        yield finer | {"substeps": water._SUBSTEPS[-1]}
