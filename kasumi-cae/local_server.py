"""Single-user, loopback-only interface. No external resources or path inputs."""

import json
import mimetypes
import os
import re
import secrets
import shutil
import signal
import tempfile
import threading
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlsplit
from zipfile import ZIP_DEFLATED, ZipFile

import air
import project as pr
from jobs import Jobs
from motion import film, waves


def packet(metadata, parts):
    """JSON header and little-endian arrays, defaulting to Float32."""
    import numpy as np

    dtype = "<f8" if metadata.get("dtype") == "float64" else "<f4"
    return b"\n".join(
        (
            json.dumps(metadata, ensure_ascii=True, allow_nan=False).encode(),
            b"".join(np.asarray(a, dtype=dtype).tobytes() for a in parts),
        )
    )


def saved_file(folder, report, q):
    """The arrays of one saved time, or of the last step at full resolution."""
    frame = int(q.get("frame", "-1"))
    if frame < -1 or frame >= len(report.get("frames", ())):
        raise ValueError("表示時刻が範囲外です。")
    file = report["frames"][frame][0] if frame >= 0 else "fields.npz"
    if not re.fullmatch("[A-Za-z0-9_-]+[.]npz", file) or (folder / file).is_symlink():
        raise ValueError("出力データ形式が違います。")
    return folder / file


def picture(folder, report, q):
    import numpy as np

    field = q["field"]
    if field not in {k[0] for k in report["fields"]}:
        raise ValueError("物理量を選択してください。")
    with np.load(saved_file(folder, report, q), allow_pickle=False) as data:
        names = "xyz" if report["dim"] == 3 else "xy"
        plane = q.get("axis", "z")
        if plane not in ("x", "y", "z") or (len(names) == 2 and plane != "z"):
            raise ValueError("切断面を確認してください。")
        pair = names.replace(plane, "")
        axes = [data[c] for c in pair]
        info = {
            "axes": pair,
            "size": [len(a) for a in axes],
            "dim": report["dim"],
            "height": None,
        }
        if "impact" in report or "arc" in report:
            # A material interface and its right trace can be one binary64
            # step apart. A Float32 cast can also erase a finite field.
            info.update(dtype="float64", rectilinear=True)
        inputs = [field]
        if all("u" + c in data for c in pair) and report["dim"] > 1:
            inputs += ["u" + c for c in pair]
        if len(names) == 3:
            normal = data[plane]
            pos = float(q.get("position", ".5"))
            if not 0 <= pos <= 1:
                raise ValueError("位置が範囲外です。")
            if "arc" in report:
                # Both transverse and axial coordinates are nonuniform.
                # Pick the left trace at a split. Use the stored shock
                # location for the exact midpoint even at large offsets.
                target = (1 - pos) * normal[0] + pos * normal[-1]
                if plane == "x" and pos == 0.5:
                    target = normal[1]
                j = int(np.searchsorted(normal, target, side="left"))
                if 0 < j < len(normal) and target - normal[j - 1] <= normal[j] - target:
                    j -= 1
                idx = min(j, len(normal) - 1)
                if plane == "x":
                    info["trace"] = "上流" if idx <= 1 else "下流"
                info.update(arc=True, normalRange=[float(normal[0]), float(normal[-1])])
            elif "impact" in report:
                target = (1 - pos) * normal[0] + pos * normal[-1]
                info["normalRange"] = [float(normal[0]), float(normal[-1])]
                # Material is independent of y and z. Both contacts
                # carry their left traces on the saved x axis.
                liquid = (
                    np.flatnonzero(data["material"][0, 0] == 2)
                    if "material" in data
                    else np.empty(0, dtype=int)
                )
                if liquid.size:
                    x = normal if plane == "x" else axes[0]
                    lo = float(x[max(0, liquid[0] - 1)])
                    hi = float(x[liquid[-1]])
                    info["liquidBounds"] = [lo, hi]
                if plane == "x" and q.get("track") == "liquid":
                    if not liquid.size:
                        raise ValueError("この時刻の断面に液相の標本がありません。")
                    # A rounded midpoint can coincide with a boundary.
                    # Prefer strictly interior samples whenever possible.
                    inside = liquid[(normal[liquid] > lo) & (normal[liquid] < hi)]
                    candidates = inside if inside.size else liquid
                    points = normal[candidates]
                    offset = (points - lo) - (hi - points)
                    idx = int(candidates[np.argmin(np.abs(offset))])
                elif plane == "y":
                    # At the slip plane resolve a tie towards positive y,
                    # just like a probe on the centre row in the viewer.
                    idx = (
                        len(normal) - 1 - int(np.argmin(np.abs(normal[::-1] - target)))
                    )
                else:
                    idx = int(np.argmin(np.abs(normal - target)))
            else:
                idx = round(pos * (len(normal) - 1))
            info.update(height=float(normal[idx]), index=idx, samples=len(normal))
            arrays = [
                np.take(data[k], idx, axis=names[::-1].index(plane)) for k in inputs
            ]
        else:
            arrays = [data[k] for k in inputs]
        return packet(dict(info, channels=inputs), axes + arrays)


def skin(folder):
    import numpy as np

    with np.load(folder / "skin.npz", allow_pickle=False) as data:
        keys = ("edges", "border") if "edges" in data else ("xyz", "tri", "pressure")
        arrays = [data[k] for k in keys]
        return packet({k: int(a.size) for k, a in zip(keys, arrays)}, arrays)


def volume(folder, report, q):
    """Whole saved fields of a three-dimensional case for the 3D view."""
    import numpy as np

    if report["dim"] != 3 or "impact" in report:
        raise ValueError("立体表示に対応していない結果です。")
    names = q["fields"].split(",")
    known = {k[0] for k in report["fields"]}
    if not 1 <= len(names) <= 4 or not set(names) <= known:
        raise ValueError("物理量を選択してください。")
    with np.load(saved_file(folder, report, q), allow_pickle=False) as data:
        axes = [data[c] for c in "xyz"]
        if "arc" in report:
            axes, arrays, info = even_volume(data, axes, names)
            return packet(info, axes + arrays)
        info = {"size": [len(a) for a in axes], "channels": names}
        return packet(info, axes + [data[k] for k in names])


def even_volume(data, axes, names):
    """Nearest saved samples on even axes, for the 3D view only.

    The saved axes hold both one-sided traces of every jump, one binary64
    step apart. Graphics hardware needs even spacing, so a jump is drawn one
    display cell wide here. Sections keep the saved samples.
    """
    import numpy as np

    even, picks = [], []
    for a, n in zip(axes, (48, 192, 40)):
        t = np.linspace(a[0], a[-1], n)
        j = np.clip(np.searchsorted(a, t), 1, len(a) - 1)
        even.append(t)
        picks.append(j - (t - a[j - 1] <= a[j] - t))
    at = np.ix_(*picks[::-1])
    front = float(axes[0][1])
    height = -1 - np.sqrt(np.maximum(0, (2 * axes[2][-1]) ** 2 - even[2] ** 2))
    info = {
        "size": [len(a) for a in even],
        "channels": names,
        "even": True,
        "front": front,
        "arc": [float(h) for h in height],
    }
    return even, [data[k][at] for k in names], info


def fine_air(folder):
    axes, velocity, fluid = air.around(folder)
    return packet({"size": [len(a) for a in axes]}, [*axes, velocity, fluid])


def tracks(folder):
    """Centres and symmetry axes of the floating bodies at every saved step."""
    import numpy as np

    rows = np.genfromtxt(folder / "bodies.csv", names=True, delimiter=",", ndmin=1)
    count = int(rows["body"].max())
    keys = ("x_m", "y_m", "z_m", "nx", "ny", "nz")
    values = np.column_stack([rows[k] for k in keys])
    return packet(
        {"count": count, "steps": len(rows) // count},
        [rows["time_s"][::count], values],
    )


def keep_picture(folder, data):
    """A small preview for the history list. The receipt does not cover it."""
    if not 100 < len(data) <= 400_000 or data[:3] != b"\xff\xd8\xff":
        raise ValueError("プレビュー画像の形式が違います。")
    part = folder / ".preview.part"
    part.write_bytes(data)
    os.replace(part, folder / ".preview.jpg")


# Choices about the screen. The port changes at every start, so the browser
# cannot remember them for this page.
CHOICES = {"theme": ("dark", "light"), "depth": ("easy", "full"), "panel": ("open", "closed")}


def settings(root, change=None):
    file = root / ".settings.json"
    try:
        kept = pr.load(file) if file.is_file() and not file.is_symlink() else {}
        kept = {k: v for k, v in kept.items() if v in CHOICES.get(k, ())}
    except (ValueError, OSError, AttributeError, TypeError):
        kept = {}
    if change is not None:
        if not isinstance(change, dict) or any(
            v not in CHOICES.get(k, ()) for k, v in change.items()
        ):
            raise ValueError("画面の設定を確認してください。")
        kept.update(change)
        pr.store(file, kept)
    return kept


def library(root):
    """The guide to the papers and the files it links to, by served path."""
    root = root.resolve()
    guide = root / "output/guide"
    try:
        linked = json.loads((guide / "files.json").read_text(encoding="utf-8"))
        own = [f for f in guide.iterdir() if f.suffix in (".html", ".css", ".js")]
        items = own + [root / name for name in linked]
    except (OSError, ValueError, TypeError):
        return {}
    found = {}
    for item in items:
        item = item.resolve()
        if item.is_file() and item.is_relative_to(root):
            found["papers/" + item.relative_to(root).as_posix()] = item
    return found


# The guide shows sources beside the papers. They open as text.
PAGES = {
    ".html": "text/html; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".js": "text/javascript; charset=utf-8",
    ".pdf": "application/pdf",
    ".svg": "image/svg+xml; charset=utf-8",
    ".png": "image/png",
}


class Server(ThreadingHTTPServer):
    # The page opens one connection per file, about forty at once. The
    # default queue of five drops some of them.
    request_queue_size = 128
    daemon_threads = True


RULES = "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' blob: data:; object-src 'none'; frame-ancestors 'none'; form-action 'none'; base-uri 'none'"
# The demonstrations of the papers are single files. They can draw, but they
# cannot call the service or load anything.
SOLO = "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data: blob:; frame-ancestors 'none'; form-action 'none'; base-uri 'none'"


class Handler(BaseHTTPRequestHandler):
    server_version = "KASUMI"
    sys_version = ""

    def setup(self):
        super().setup()
        self.connection.settimeout(30)

    def log_message(self, *args):
        # Keep the random session URL out of request logs.
        pass

    def headers_for(self, length, kind, status=200, rules=RULES):
        self.send_response(status)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(length))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header(
            "Content-Security-Policy",
            rules,
        )

    def send(self, data, kind="application/json; charset=utf-8", status=200, rules=RULES):
        if not isinstance(data, bytes):
            data = json.dumps(data, ensure_ascii=False, allow_nan=False).encode()
        self.headers_for(len(data), kind, status, rules)
        self.end_headers()
        self.wfile.write(data)

    def archive(self, folder):
        receipt = pr.load(folder / "receipt.json")
        files = pr.datafiles(folder)
        if {p.name: pr.digest(p) for p in files} != receipt["files"]:
            raise ValueError("保存後に変更されたファイルがあります。")
        with tempfile.TemporaryFile() as f:
            with ZipFile(f, "w", compression=ZIP_DEFLATED, compresslevel=2) as z:
                for p in [*files, folder / "receipt.json"]:
                    z.write(p, p.name)
            self.headers_for(f.tell(), "application/zip")
            self.send_header(
                "Content-Disposition",
                f'attachment; filename="KASUMI-{folder.name}.zip"',
            )
            self.end_headers()
            f.seek(0)
            shutil.copyfileobj(f, self.wfile)

    def thermo(self, size):
        from solvers import thermo_archive as ta
        from solvers.thermo_case import strict_json

        if size > 2 * ta.CASE_BYTES:
            raise ValueError("物性表のリクエストは192 KiB以下にしてください。")
        raw = self.rfile.read(size)
        if len(raw) != size:
            raise ValueError("受け取った物性表が途中で切れています。")
        if not self.server.thermo_slots.acquire(blocking=False):
            raise ValueError("物性表を計算中です。しばらく待って再実行してください。")
        try:
            result, files = ta.analyze(strict_json(raw))
            payload = ta.archive(files)
            key = secrets.token_hex(12)
            with self.server.thermo_lock:
                cache = self.server.thermo_cache
                if len(cache) >= 8:
                    del cache[next(iter(cache))]
                cache[key] = payload
            self.send({"result": result, "download": f"thermo/{key}/bundle"})
        finally:
            self.server.thermo_slots.release()

    def thermo_bundle(self, key):
        with self.server.thermo_lock:
            payload = self.server.thermo_cache.get(key)
        if payload is None:
            return self.send({"error": "再計算してから保存してください。"}, status=404)
        self.headers_for(len(payload), "application/zip")
        self.send_header(
            "Content-Disposition", 'attachment; filename="KASUMI-thermo.zip"'
        )
        self.end_headers()
        self.wfile.write(payload)

    def dispatch(self, post):
        srv = self.server
        jobs = srv.jobs
        url = urlsplit(self.path)
        origin = self.headers.get("Origin")
        if (
            not url.path.startswith(srv.prefix)
            or self.headers.get("Host") != srv.address
            or url.netloc
            or url.scheme
            or (origin is not None and origin != "http://" + srv.address)
            or self.headers.get("Sec-Fetch-Site") not in (None, "same-origin", "none")
            or (post and self.headers.get("X-Kasumi") != "1")
        ):
            return self.send(
                {"error": "ローカル画面を開き直してください。"}, status=403
            )
        path = url.path[len(srv.prefix) :]
        if post:
            n = int(self.headers.get("Content-Length", "0"))
            if not 0 <= n <= pr.MAX_BYTES + 16384 or self.headers.get(
                "Transfer-Encoding"
            ):
                raise ValueError("ファイルは24 MiB以下にしてください。")
            if path == "thermo":
                return self.thermo(n)
            if path == "run":
                body = self.rfile.read(n)
                line, _, data = body.partition(b"\n")
                if len(line) > 16384 or len(body) != n:
                    raise ValueError("設定データを読み込めません。")
                return self.send(jobs.add(json.loads(line), data or None))
            if path == "settings":
                if n > 256:
                    raise ValueError("画面の設定を確認してください。")
                change = json.loads(self.rfile.read(n))
                with jobs.lock:
                    return self.send(settings(jobs.root, change))
            if path.endswith("/cancel"):
                jobs.cancel(path[:-7])
                return self.send(True)
            if path.endswith("/preview"):
                folder = jobs.path(path[:-8], True)
                keep_picture(folder, self.rfile.read(n))
                jobs.history[folder.name]["preview"] = True
                return self.send(True)
            if path.endswith("/remove"):
                jobs.remove(path[:-7])
                return self.send(True)
            if path.endswith("/restore"):
                jobs.restore(path[:-8])
                return self.send(True)
        elif path in srv.static:
            item = srv.static[path]
            kind = mimetypes.guess_type(str(item))[0] or "application/octet-stream"
            text = item.suffix in (".js", ".css", ".html", ".svg")
            return self.send(
                item.read_bytes(), kind + ("; charset=utf-8" if text else "")
            )
        elif path in srv.library:
            item = srv.library[path]
            solo = item.suffix == ".html" and "/output/guide/" not in path
            return self.send(
                item.read_bytes(),
                PAGES.get(item.suffix, "text/plain; charset=utf-8"),
                rules=SOLO if solo else RULES,
            )
        elif path == "papers":
            return self.send("papers/output/guide/index.html" in srv.library)
        elif path == "settings":
            return self.send(settings(jobs.root))
        elif path == "thermo/examples":
            return self.send(
                {
                    name: (pr.ROOT / "examples" / f"thermo-{name}.csv").read_text(
                        encoding="utf-8"
                    )
                    for name in ("planes", "lens", "sensor", "known", "double")
                }
            )
        elif re.fullmatch("thermo/[0-9a-f]{24}/bundle", path):
            return self.thermo_bundle(path.split("/")[1])
        elif path == "models":
            return self.send(pr.SPECS)
        elif path == "list":
            return self.send(jobs.rows())
        elif path.count("/") == 1:
            name, view = path.split("/")
            folder = jobs.path(name, True)
            report = pr.load(folder / "report.json")
            if view == "result":
                return self.send(dict(report, hasSkin=(folder / "skin.npz").is_file()))
            if view == "plane":
                q = {k: v[-1] for k, v in parse_qs(url.query, max_num_fields=6).items()}
                return self.send(picture(folder, report, q), "application/octet-stream")
            if view == "skin" and (folder / "skin.npz").is_file():
                return self.send(skin(folder), "application/octet-stream")
            if view == "volume":
                q = {k: v[-1] for k, v in parse_qs(url.query, max_num_fields=2).items()}
                return self.send(volume(folder, report, q), "application/octet-stream")
            if view == "air" and (folder / "projection.npz").is_file():
                return self.send(fine_air(folder), "application/octet-stream")
            if view == "tracks" and (folder / "bodies.csv").is_file():
                return self.send(tracks(folder), "application/octet-stream")
            if view == "motion":
                q = parse_qs(url.query, max_num_fields=1)
                if "fields" in q:
                    names = q["fields"][-1].split(",")
                    known = {k[0] for k in report["fields"]}
                    if not 1 <= len(names) <= 4 or not set(names) <= known:
                        raise ValueError("物理量を選択してください。")
                    make = (
                        waves.layers
                        if "arc" in report
                        else waves.pulse
                        if "impact" in report
                        else waves.film
                    )
                    return self.send(
                        packet(*make(folder, names)), "application/octet-stream"
                    )
                if "frame" in q:
                    data = film.frame(folder, int(q["frame"][-1]))
                    return self.send(data, "application/octet-stream")
                gas = (folder / "shock-budget.json").is_file()
                return self.send(srv.films.request(folder, waves if gas else film))
            if view == "preview":
                picture_file = folder / ".preview.jpg"
                if picture_file.is_file():
                    return self.send(picture_file.read_bytes(), "image/jpeg")
            if view == "bundle":
                return self.archive(folder)
            if view == "verify":
                return self.send(pr.verify(folder))
        self.send({"error": "対象がありません。"}, status=404)

    def respond(self, post):
        try:
            self.dispatch(post)
        except (BrokenPipeError, ConnectionResetError, TimeoutError):
            pass
        except (
            ArithmeticError,
            ValueError,
            RuntimeError,
            KeyError,
            TypeError,
            IndexError,
            OSError,
        ) as e:
            self.send(
                {
                    "error": str(e)
                    if isinstance(e, (RuntimeError, ValueError))
                    else "入力と保存データを確認してください。"
                },
                status=400,
            )

    def do_POST(self):
        self.respond(True)

    def do_GET(self):
        self.respond(False)


def application(root):
    static = pr.ROOT / "web"
    server = Server(("127.0.0.1", 0), Handler)
    try:
        server.jobs = Jobs(root)
        server.films = film.Films()
    except Exception:
        server.server_close()
        raise
    server.address = "127.0.0.1:" + str(server.server_port)
    server.prefix = "/" + secrets.token_urlsafe(24) + "/"
    server.thermo_cache = {}
    server.thermo_slots = threading.BoundedSemaphore(2)
    server.thermo_lock = threading.Lock()
    server.static = {
        f.name: f
        for f in static.iterdir()
        if f.suffix in (".js", ".css", ".html", ".svg", ".jpg")
    }
    server.static[""] = static / "index.html"
    server.library = library(pr.ROOT.parent / "research")
    return server


def serve(root, launch, parent):
    stopping = threading.Event()
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: stopping.set())
    with application(root) as server:
        try:
            url = "http://" + server.address + server.prefix
            print(url, flush=True)
            if launch:
                webbrowser.open(url)
            server.timeout = 0.35
            while not stopping.is_set() and (not parent or os.getppid() == parent):
                server.handle_request()
        finally:
            server.jobs.close()
