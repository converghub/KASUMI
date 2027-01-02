"""CAD-to-mesh pipeline. The mesher supplies geometry and connectivity only."""

from __future__ import annotations

import io
import math
from dataclasses import dataclass
from pathlib import Path

import numpy as np

from .simplex import Mesh, MeshCapacityError

THREE = {"round", "duct", "sphere", "cuboid", "solid", "annular"}
CHANNELS = {"round", "duct", "channel", "annular"}
FILE_SHAPES = {"solid", "profile"}


def solid_bounds(body):
    """Recover directional extrema by OCCT distances to six exterior planes.

    The mesher's bounding_box may enclose the Bezier control polygon.
    It is suitable for placing disjoint planes, not for scaling a part.
    """
    import netgen.occ as oc

    box = np.asarray([tuple(v) for v in body.bounding_box])
    pad = float(np.ptp(box, axis=0).max())
    if not np.isfinite(box).all() or not math.isfinite(pad) or pad <= 1.0e-9:
        raise ValueError("立体の外接範囲を読み取れません。")
    bounds = box.copy()
    for k in range(3):
        for j, direction in enumerate((-1, 1)):
            at = box[j, k] + direction * pad
            corners = []
            for x, y in ((0, 0), (1, 0), (1, 1), (0, 1)):
                point = [at] * 3
                for i, s in enumerate((x, y), 1):
                    point[(k + i) % 3] = box[s, (k + i) % 3] + (2 * s - 1) * pad
                corners.append(oc.Vertex(oc.Pnt(*point)))
            plane = oc.Face(oc.MakePolygon(corners + corners[:1]))
            bounds[j, k] = at - direction * body.Distance(plane)
    if (
        not np.isfinite(bounds).all()
        or np.any(bounds[1] <= bounds[0])
        or np.any(bounds[0] < box[0] - 1.0e-6 * pad)
        or np.any(bounds[1] > box[1] + 1.0e-6 * pad)
    ):
        raise ValueError("立体の面との距離から整合した外形寸法を求められません。")
    return bounds


def file_body(path, size):
    """Import one connected solid. Set largest pre-rotation span to size."""
    import netgen.occ as oc

    if not path or not Path(path).is_file():
        raise ValueError("STEP または閉じた STL・OBJ を読み込んでください。")
    path = Path(path)
    if path.stat().st_size > 24 * 1024**2:
        raise ValueError("形状ファイルを24 MiB以下にしてください。")
    ext = path.suffix.lower()
    if ext in (".stp", ".step"):
        data = path.read_bytes().upper()
        if b"ISO-10303-21;" not in data[:1024] or any(
            x in data
            for x in (
                b"EXTERNAL_SOURCE",
                b"EXTERNAL_REFERENCE",
                b"EXTERNALLY_DEFINED",
                b"DOCUMENT_FILE(",
                b"REFERENCE;",
                b"ANCHOR;",
            )
        ):
            raise ValueError("参照先を含まない単一ソリッドの STEP で保存してください。")
        shape = oc.OCCGeometry(str(path)).shape
        if len(shape.solids) != 1 or len(shape.faces) != len(shape.solids[0].faces):
            raise ValueError("連結した閉じた1個のソリッドにまとめてください。")
        body = shape.solids[0]
        if len(body.faces) > 5000 or len(body.shells) != 1:
            raise ValueError("内部の閉空間を取り除き、面数を5000以下にしてください。")
        dims = solid_bounds(body)
        mid = dims.mean(axis=0)
        span = float(np.ptp(dims, axis=0).max())
        if not math.isfinite(span) or span <= 1.0e-6:
            raise ValueError("STEP の外形寸法を読み取れません。")
        body = body.Move(oc.Vec(*(-mid))).Scale(oc.Pnt(0, 0, 0), size / span)
    elif ext in (".obj", ".stl"):
        body = faceted(path, size)
    else:
        raise ValueError("立体読込みは STEP・STP・OBJ・STL に対応しています。")
    if not (math.isfinite(body.mass) and body.mass > 1.0e-10 and len(body.solids) == 1):
        raise ValueError("形状から正の体積を確認できません。")
    return body


def faceted(path, size):
    import netgen.occ as oc
    import trimesh

    # Use a byte stream without a material or texture resolver.
    mesh = trimesh.load_mesh(
        io.BytesIO(path.read_bytes()),
        file_type=path.suffix.lower()[1:],
        skip_materials=True,
        process=True,
    )
    if not isinstance(mesh, trimesh.Trimesh) or not (4 <= len(mesh.faces) <= 3000):
        raise ValueError("表面を三角形4〜3000枚で表した STL・OBJ にしてください。")
    if (
        not np.isfinite(mesh.vertices).all()
        or not mesh.is_watertight
        or mesh.body_count != 1
    ):
        raise ValueError("穴・離れた部品・非有限座標のない閉じた1個の立体が必要です。")
    mesh.fix_normals()
    if not mesh.is_volume or not mesh.is_winding_consistent:
        raise ValueError("三角形の向きと体積を確認してください。")
    vertices = (
        (mesh.vertices - mesh.bounds.mean(axis=0)) * size / float(mesh.extents.max())
    )
    tri = vertices[mesh.faces]
    area = np.linalg.norm(
        np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0]), axis=1
    )
    if area.min() < 1e-10 * size * size:
        raise ValueError("面積がほぼゼロの三角形があります。形状を修復してください。")
    points = [oc.Vertex(oc.Pnt(*x)) for x in vertices]
    pieces = [
        oc.Face(oc.MakePolygon([points[k] for k in (*abc, abc[0])]))
        for abc in mesh.faces
    ]
    closed = oc.Sew(pieces, 1e-8)
    if len(closed.shells) != 1 or len(closed.faces) != len(pieces):
        raise ValueError("三角形の縫い合わせに失敗しました。")
    body = oc.Solid(closed.shells[0]).UnifySameDomain()
    volume = mesh.volume * (size / float(mesh.extents.max())) ** 3
    if not math.isclose(body.mass, volume, rel_tol=2.0e-6):
        raise ValueError("立体化の前後で体積が一致しません。")
    return body


def outline(path, size):
    """Simple ordered 2D polygon, with optional repeated endpoint."""
    from netgen.occ import WorkPlane
    from shapely.geometry import Polygon
    from shapely.geometry.polygon import orient

    if not path or Path(path).suffix.lower() not in (".csv", ".dat", ".txt"):
        raise ValueError("輪郭の2列座標ファイルを読み込んでください。")
    if Path(path).stat().st_size > 128 * 1024:
        raise ValueError("輪郭は128 KiB以下にしてください。")
    values = []
    for line in Path(path).read_text(encoding="utf-8-sig").splitlines():
        tokens = line.split("#", 1)[0].replace(",", " ").split()
        if not tokens or (not values and [s.lower() for s in tokens] == ["x", "y"]):
            continue
        if len(tokens) != 2:
            raise ValueError("輪郭を x,y の順に1点ずつ、外周に沿って記入してください。")
        values.append([float(n) for n in tokens])
    if len(values) < 3 or len(values) > 501 or not np.isfinite(values).all():
        raise ValueError("有限な座標を3〜500点で指定してください。")
    xy = np.array(values)
    if np.array_equal(xy[0], xy[-1]):
        xy = xy[:-1]
    if len(xy) < 3 or len(np.unique(xy, axis=0)) != len(xy):
        raise ValueError("輪郭の重複点を取り除いてください。")
    mins = xy.min(axis=0)
    extent = xy.max(axis=0) - mins
    if not np.isfinite(extent).all() or min(extent) <= 0:
        raise ValueError("輪郭の幅と高さを確認してください。")
    xy = (xy - mins - 0.5 * extent) * size / max(extent)
    poly = Polygon(xy)
    if not poly.is_valid or poly.area < 1.0e-9 or poly.minimum_clearance < 1.0e-6:
        raise ValueError("輪郭の交差、重複、極小の辺を取り除いてください。")
    xy = np.asarray(orient(poly, sign=1.0).exterior.coords[:-1])
    if len(xy) > 500:
        raise ValueError("頂点を500点以下にしてください。")
    obj = WorkPlane().MoveTo(*xy[0])
    for a in xy[1:]:
        obj.LineTo(*a)
    return obj.Close().Face()


def _block(p, scale, d):
    import netgen.occ as oc

    size = p["size"] / scale
    if p["shape"] == "circle":
        # Four arcs preserve the front and rear pressure taps as P1 nodes.
        path = oc.WorkPlane().MoveTo(size / 2, 0).Direction(0, 1)
        for _ in range(4):
            path.Arc(size / 2, 90)
        shape = path.Face()
    elif p["shape"] == "profile":
        shape = outline(p.get("_geometry"), size)
    elif p["shape"] == "solid":
        shape = file_body(p.get("_geometry"), size)
    elif p["shape"] == "sphere":
        shape = oc.Sphere(oc.Pnt(0, 0, 0), size / 2)
    elif p["shape"] in ("plate", "cuboid"):
        thickness = p["thickness"] / scale
        if d == 2:
            shape = oc.WorkPlane().RectangleC(size, thickness).Face()
        else:
            v = 0.5 * np.array([size, thickness, p["span"] / scale])
            shape = oc.Box(oc.Pnt(*(-v)), oc.Pnt(*v))
    else:
        raise ValueError("指定された物体種別を読み取れません。")
    delta = [p["cx"] / scale, p["cy"] / scale, p["cz"] / scale if d == 3 else 0.0]
    if p["shape"] not in ("circle", "sphere"):
        if d == 3 and p.get("pitch"):
            shape = shape.Rotate(oc.Axis(oc.Pnt(0, 0, 0), oc.Dir(0, 1, 0)), p["pitch"])
        if p.get("angle"):
            shape = shape.Rotate(oc.Axis(oc.Pnt(0, 0, 0), oc.Dir(0, 0, 1)), p["angle"])
    return shape.Move(oc.Vec(*delta))


@dataclass
class Channel:
    grid: Mesh
    shape: str
    extents: np.ndarray
    volume: float
    body_volume: float
    area: float
    refarea: float
    hydraulic: float
    resistance: float
    inlet: object
    mesh_attempts: tuple = ()


def _graded_grid(generate, d, levels, has_body):
    """Keep every imposed size and the element cap. Retry capacity errors only."""
    rates = (0.16,) if d == 2 else ((0.26, 0.31, 0.36) if has_body else (0.26,))
    attempts = []
    for grading in rates:
        mesh = generate(grading)
        for _ in range(levels):
            mesh.Refine()
        try:
            grid = Mesh(mesh)
        except MeshCapacityError as exc:
            attempts.append((grading, exc.cells))
            if grading == rates[-1]:
                raise
        else:
            attempts.append((grading, grid.m))
            return grid, tuple(attempts)


def rectangular(width):
    """Fully developed rectangular duct. Returns mean-one profile and G*H²/(μU)."""
    a, b = sorted((1.0, width))
    modes = np.arange(1, 202, 2)
    u = modes * math.pi
    mean = (
        a
        * a
        / 12
        * (1 - 192 * a / (b * math.pi**5) * np.sum(np.tanh(u * b / (2 * a)) / modes**5))
    )

    def profile(pt):
        y, z = (pt[:, 1], pt[:, 2]) if width >= 1 else (pt[:, 2], pt[:, 1])
        zz = np.clip(z[:, None], 0, b)
        ratio = (np.exp(-zz * u / a) + np.exp(-(b - zz) * u / a)) / (
            1 + np.exp(-b * u / a)
        )
        return (
            0.5 * y * (a - y)
            - 4 * a * a * np.sum(np.sin(y[:, None] * u / a) * ratio / u**3, axis=1)
        ) / mean

    return profile, 1 / mean


def circular(inner):
    """Dirichlet cylinder/annulus profiles normalized by bulk speed."""
    R = 0.5
    if not inner:
        return lambda p: 2 * (1 - 4 * np.sum((p[:, 1:] - 0.5) ** 2, axis=1)), 32.0
    r = 0.5 * inner
    ratio = (R * R - r * r) / math.log(R / r)
    factor = R * R + r * r - ratio

    def profile(pt):
        a = np.clip(np.linalg.norm(pt[:, 1:] - 0.5, axis=1), r, R)
        return 2 * (R * R - a * a - ratio * np.log(R / a)) / factor

    return profile, 8 / factor


def channel(p, levels=None):
    """Create a channel with or without an internal no-slip surface."""
    import netgen.occ as oc

    if levels is None:
        levels = p.get("levels", 0)
    scale = p["height"]
    kind = p["shape"]
    d = 3 if kind in THREE else 2
    length = p["length"] / scale
    ring = kind in ("round", "annular")
    width = 1.0 if ring or d == 2 else p["width"] / scale
    divisions = p["resolution"]
    span = np.array([length, 1.0, width])[:d]
    if length < 0.5 or length > 60 or not 0.15 <= width <= 8:
        raise ValueError(
            "流路の縦横比を見直してください。長さ/高さは0.5〜60、奥行/高さは0.15〜8です。"
        )
    rough = length * width * (divisions * 2**levels) ** d
    if rough > (39000 if d == 2 else 3500):
        raise ValueError(
            "予定格子が大きすぎます。流路の縦横比か分割数を小さくしてください。"
        )
    if d == 2:
        domain = oc.Rectangle(length, 1.0).Face()
        area, hydraulic = 1.0, 2.0

        def profile(x):
            return 6 * x[:, 1] * (1 - x[:, 1])

        resistance = 12.0
    elif ring:
        hole = p["bore"] / scale if kind == "annular" else 0.0
        if kind == "annular" and not 0.05 <= hole <= 0.84:
            raise ValueError("内筒直径を外径の5〜84%に指定してください。")

        def tube(r):
            return oc.Cylinder(oc.Pnt(0, 0.5, 0.5), oc.Dir(1, 0, 0), r, length)

        domain = tube(0.5)
        if hole:
            domain = domain - tube(hole / 2)
        area = math.pi / 4 * (1 - hole**2)
        hydraulic = 1 - hole
        profile, resistance = circular(hole)
    else:
        domain = oc.Box(oc.Pnt(0, 0, 0), oc.Pnt(length, 1, width))
        area, hydraulic = width, 2 * width / (1 + width)
        profile, resistance = rectangular(width)

    def sides(obj):
        return obj.edges if d == 2 else obj.faces

    sides(domain).name = "wall"
    refarea = body_volume = 0.0
    if kind not in CHANNELS:
        if p["size"] / scale < 0.004:
            raise ValueError(
                "物体が流路に比べ小さすぎます。高さの0.4%以上にしてください。"
            )
        body = _block(p, scale, d)
        bb = (
            solid_bounds(body)
            if kind == "solid"
            else np.array([tuple(x) for x in body.bounding_box])[:, :d]
        )
        if np.any(bb[0] < 0.001) or np.any(span - bb[1] < 0.001):
            raise ValueError(
                "物体の外接箱が壁・入口・出口に近すぎます。中心位置か寸法を変更してください。"
            )
        ext = bb[1] - bb[0]
        if ext.min() < 0.001:
            raise ValueError("物体が薄すぎます。格子に合う寸法を選択してください。")
        refarea = float(np.prod(ext[1:]))
        if kind == "circle":
            refarea = p["size"] / scale
        if kind == "sphere":
            refarea = math.pi / 4 * (p["size"] / scale) ** 2
        body_volume = body.mass
        sides(body).name = "body"
        domain = domain - body
        if not sides(domain)["body"]:
            raise ValueError(
                "物体の境界を認識できません。立体と流路の配置を確認してください。"
            )
        feature = math.sqrt(float(ext.min() * ext.max()))
        if kind in ("circle", "sphere"):
            feature = p["size"] / scale
        sides(domain)["body"].maxh = (
            min(1.0, feature * (0.54 if d == 2 else 1.25))
            / divisions
            / p.get("surface_refine", 1.0)
        )
        if d == 3 and p.get("edge_refine", 1.0) > 1:
            h = min(1.0, feature * 1.25) / divisions / p.get("surface_refine", 1.0)
            sides(domain)["body"].edges.maxh = h / p["edge_refine"]
    sides(domain).Min(oc.X).name = "inlet"
    sides(domain).Max(oc.X).name = "outlet"
    if d == 3:
        domain.mat("fluid")
    volume = sum(part.mass for part in (domain.faces if d == 2 else domain.solids))
    if abs(volume - (area * length - body_volume)) > 3.0e-6 * area * length:
        raise ValueError(
            "差し引いた体積が立体の体積と合いません。モデルを見直してください。"
        )
    def generate(grading):
        return oc.OCCGeometry(domain, dim=d).GenerateMesh(
            maxh=1 / divisions, grading=grading
        )

    g, attempts = _graded_grid(generate, d, levels, body_volume > 0)
    if ("body" in g.bnodes) != (body_volume > 0):
        raise ValueError("計算格子に物体面を保存できません。")
    if (
        np.abs(g.points[g.bnodes["inlet"], 0]).max() > 1.0e-7
        or np.abs(g.points[g.bnodes["outlet"], 0] - length).max() > 1.0e-7
    ):
        raise ValueError("入口・出口面の位置が一致しません。")
    return Channel(
        g,
        kind,
        span,
        volume,
        body_volume,
        area,
        refarea,
        hydraulic,
        resistance,
        profile,
        attempts,
    )
