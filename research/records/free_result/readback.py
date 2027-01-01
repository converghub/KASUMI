"""Independently check the serialized VTK artifact with meshio and NumPy."""
from hashlib import sha256
from pathlib import Path
import sys

import meshio
import numpy as np

path = Path(sys.argv[1])
receipt = Path(__file__).with_name("benchmark.sha256").read_text().split()[0]
if sha256(path.read_bytes()).hexdigest() != receipt:
    raise ValueError("grid digest mismatch")
mesh = meshio.read(path)
data = mesh.point_data
cells = mesh.cells_dict["hexahedron"]
np.testing.assert_equal(cells.shape, (8192, 8))
np.testing.assert_equal(mesh.points.shape, (9537, 3))
np.testing.assert_array_equal(np.unique(cells), np.arange(9537))
k, j, i = np.indices((17, 33, 17)).reshape(3, -1)
x, y, z = i / 8 - 1, j / 16 - 1, k / 8 - 1
labels = np.column_stack((x, y, z))
np.testing.assert_array_equal(data["reference"], labels)
distance = (x + .5)**2 + (y + .5)**2 + z**2 - .25**2
np.testing.assert_array_equal(data["sphere_level"].ravel(), distance)
np.testing.assert_array_equal(data["phase"].ravel(), np.where(distance <= 0, 2, x <= 0))
velocity = labels.copy()
velocity[:, 0] += np.maximum(y, 0)**2
position = labels + velocity / 2
np.testing.assert_array_equal(mesh.points, labels + data["velocity"] / 2)
for key, actual, target, bound in (
    ("position_error", mesh.points, position, 1/512),
    ("velocity_error", data["velocity"], velocity, 1/256),
):
    error = np.abs(actual - target).max(axis=1)
    np.testing.assert_array_equal(data[key].ravel(), error)
    np.testing.assert_equal(error.max(), bound)
    np.testing.assert_array_equal(error[(x == 0) & (y == 1/16) & (z == 0)], [bound])
    print(key, "max =", error.max(), "at", int(np.sum(error == bound)), "points")
print(f"Verified {len(mesh.points)} labels and {len(cells)} hexahedra")
