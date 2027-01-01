"""二つの三相立方体が対向する等速運動の初回接触を有理数で判定します。

初速は mach × sound です。sound は指定した基準速度です。圧力則から
気体の初期音速は √2、液体は 1 です。入力は整数・小数・分数、約分後は分子・分母各64桁以内です。
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import pairwise, product
from pathlib import Path
from xml.etree import ElementTree as ET

from .cubic_flux import rational


def analyze(mach: str, sound: str, time: str, *, vtk: Path | None = None):
    """Apply the closed-interval criterion of Kasumi.FreeBoundary.Horizon.Boxes."""
    mach, sound, time = map(rational, (mach, sound, time))
    if mach < 0 or sound <= 0 or time < 0:
        raise ValueError("mach と time は非負、sound は正にしてください。")
    speed = mach * sound
    travel = time * speed
    if travel < 1:
        status = "separated"
    elif travel == 1:
        status = "contact"
    else:
        status = "past_contact"
    report = {
        "input": {"mach": str(mach), "sound": str(sound), "time": str(time)},
        "speed": str(speed),
        "contact_time": str(1 / speed) if speed else None,
        "face_gap": str(2 * (1 - travel)) if travel <= 1 else None,
        "injective_on_interval": travel < 1,
        "nonpenetrating_on_interval": travel <= 1,
        "initial_mach": {"gas_squared": str(speed**2 / 2), "liquid": str(speed)},
        "status": status,
        "scope": (
            "sound は指定した基準速度。気体の初期マッハ数は二乗値、液体は値を表示。"
            "閉区間の単射性と、表面だけの接触を許す場合の存在条件を別々に判定。"
            "接触を越える継続には両面の中心で C¹ を仮定。衝突後の応答は計算しません。"
        ),
    }
    if vtk is not None:
        if travel >= 1:
            raise ValueError("接触時刻以降の配置は出力できません。")
        if vtk.suffix.lower() != ".vtu":
            raise ValueError("出力先は拡張子 .vtu の新規ファイルを指定してください。")
        data = _snapshot(speed, travel)
        with vtk.open("xb") as stream:
            stream.write(data)
        report["vtk"] = str(vtk)
    return report


def _array(parent, name, values, kind="Float64", components=1):
    node = ET.SubElement(
        parent,
        "DataArray",
        Name=name,
        type=kind,
        NumberOfComponents=str(components),
        format="ascii",
    )
    node.text = " ".join(map(str, values))


def _snapshot(speed: Q, travel: Q) -> bytes:
    # Four cells per axis fit the waterline z=0 and both internal solids
    # |x ± 2|, |y|, |z| ≤ 1/2 exactly. Each cube has its own point indices.
    axis = [Q(i, 2) for i in range(-2, 3)]
    reference, points, velocity, connectivity, phase = [], [], [], [], []
    previous = None
    for center, direction in ((-2, 1), (2, -1)):
        x0 = [center + a for a in axis]
        x = [float(a + direction * travel) for a in x0]
        # Check the serialized mesh and also the face position reconstructed
        # from a binary64 translation. Never publish rounded contact.
        if float(travel) >= 1 or (previous is not None and previous >= x[0]):
            raise ValueError("Float64 では面間距離を保持できません。")
        if any(a >= b for a, b in pairwise(x)):
            raise ValueError("Float64 で体積セルが潰れます。")
        if travel > 0 and any(a == b for a, b in zip(x0, x, strict=True)):
            raise ValueError("Float64 では移動量を保持できません。")
        previous = x[-1]
        base = len(points) // 3
        for z, y, i in product(axis, axis, range(5)):
            reference.extend((float(x0[i]), float(y), float(z)))
            points.extend((x[i], float(y), float(z)))
            velocity.extend((float(direction * speed), 0, 0))
        for k, j, i in product(range(4), repeat=3):
            start = base + i + 5 * j + 25 * k
            # VTK_HEXAHEDRON, bottom and top in the same right-handed order.
            connectivity.extend(start + a for a in (0, 1, 6, 5, 25, 26, 31, 30))
            solid = all(a in (1, 2) for a in (i, j, k))
            phase.append(2 if solid else int(k < 2))

    root = ET.Element(
        "VTKFile", type="UnstructuredGrid", version="1.0", byte_order="LittleEndian"
    )
    piece = ET.SubElement(
        ET.SubElement(root, "UnstructuredGrid"),
        "Piece",
        NumberOfPoints=str(len(points) // 3),
        NumberOfCells=str(len(phase)),
    )
    _array(ET.SubElement(piece, "Points"), "position", points, components=3)
    cells = ET.SubElement(piece, "Cells")
    _array(cells, "connectivity", connectivity, "Int32")
    _array(cells, "offsets", range(8, len(connectivity) + 1, 8), "Int32")
    _array(cells, "types", [12] * len(phase), "UInt8")
    labels = ET.SubElement(piece, "PointData", Vectors="velocity")
    _array(labels, "reference_position", reference, components=3)
    _array(labels, "velocity", velocity, components=3)
    materials = ET.SubElement(piece, "CellData", Scalars="phase")
    _array(materials, "phase", phase, "UInt8")  # gas 0, liquid 1, solid 2
    _array(materials, "density", (1 + p for p in phase))
    ET.indent(root)
    return ET.tostring(root, encoding="utf-8", xml_declaration=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mach", required=True, help="初速度と基準速度の比")
    parser.add_argument("--sound", required=True, help="正の基準速度")
    parser.add_argument("--time", required=True, help="判定する区間の終端時刻")
    parser.add_argument("--vtk", type=Path, help="接触前の三次元配置を新規 .vtu に保存")
    args = parser.parse_args()
    try:
        result = analyze(args.mach, args.sound, args.time, vtk=args.vtk)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
