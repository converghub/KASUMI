"""Binary VTK output for rectilinear samples."""

import numpy as np


def write_vtk(stream, fields, schema, title, *, vector_name="velocity_plus"):
    """Legacy binary rectilinear output, shared by writer and replay."""

    def line(s):
        stream.write((s + "\n").encode("ascii"))

    def numbers(x):
        stream.write(np.asarray(x, dtype=">f8").tobytes(order="C"))
        stream.write(b"\n")

    line("# vtk DataFile Version 3.0")
    line(title)
    line("BINARY")
    line("DATASET RECTILINEAR_GRID")
    line("DIMENSIONS " + " ".join(str(fields[k].size) for k in "xyz"))
    for k in "xyz":
        line(f"{k.upper()}_COORDINATES {fields[k].size} double")
        numbers(fields[k])
    line(f"POINT_DATA {fields['pressure'].size}")
    for key, *_ in schema:
        line(f"SCALARS {key} double 1")
        line("LOOKUP_TABLE default")
        numbers(fields[key])
    line(f"VECTORS {vector_name} double")
    numbers(np.stack([fields["u" + k] for k in "xyz"], axis=-1))
