"""Deliberately nonconforming P2 input. No claim about generated meshes."""

from fractions import Fraction as F

import numpy as np
import polys as P
from check_domain import Grid

from solvers import face, moments


def seam():
    pts = np.asarray(P.nodes(2), float)
    x, y = pts.T
    bent = np.column_stack((x, -x * (1 - x) - y))
    points = np.vstack((pts, bent[2:]))
    cells = np.array([[0, 1, 2, 3, 4, 5], [0, 1, 6, 7, 8, 9]])
    velocity = np.tile([[1.0, 0.0]], (len(points), 1))
    a, b = (P.solve_pull(points[row], velocity[row], [F(0)] * 3)[2] for row in cells)
    jump = P.add(P.normal(a, 2), P.normal(b, 2))
    zeroth = P.integral(jump, 2, 2)
    first = P.integral(P.mul(P.basis((1, 0)), jump), 2, 2)
    assert zeroth == 0 and first == F(-1, 6)
    print(f"exact jump_integral={zeroth} jump_x_moment={first}")
    try:
        g = Grid(points, cells)
        f = face.Faces(g)
        w, t, _, r = f.velocity(velocity)
        data = {
            "nodes": cells,
            "face": f.idx,
            "sign": f.sign,
            "velocity": velocity,
            "raw": r,
        }
        n, den = moments.integrated(data, points)
        a = f.idx[0, 2]
        assert a == f.idx[1, 2] and n[a] == 0
        S = f.advection(velocity, w, t, r)
    except ValueError as error:
        assert "共有辺の中間節点が一致しません" in str(error)
        print("rejected by the solver", error)
        return
    z = points[:, 0] @ (S @ np.ones(g.n))
    imbalance = abs(f.B @ t).max()
    print(
        f"nonconforming_input_accepted integrated_F={F(n[a], den)} "
        f"max_abs_Bt={imbalance:.3g} x_test_S1={z:.12g} expected={float(-first / 2):.12g}"
    )
    assert imbalance < 1e-12 and abs(z - float(-first / 2)) < 1e-12
    raise AssertionError("nonconforming midpoint was accepted")


if __name__ == "__main__":
    seam()
