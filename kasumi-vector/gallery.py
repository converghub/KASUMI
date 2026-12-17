"""Build a local comparison viewer from 20 lossless 4K WebP stills."""

import argparse
import base64
from pathlib import Path
import tempfile


HERE = Path(__file__).resolve().parent
SOURCES = ("prism", "live", "control", "norm", "vector")
FRAMES = (24, 399, 735, 1092)
MARK = b"<!--KASUMI_STILLS-->"


def still(path: Path) -> bytes:
    """Check the WebP container, VP8L signature and native image size."""
    buf = path.read_bytes()
    if (buf[:4] != b"RIFF" or buf[8:12] != b"WEBP"
            or int.from_bytes(buf[4:8], "little") + 8 != len(buf)):
        raise ValueError(f"Invalid WebP file: {path}")
    i = 12
    while i + 8 <= len(buf):
        name = buf[i:i + 4]
        size = int.from_bytes(buf[i + 4:i + 8], "little")
        start = i + 8
        i = start + size + (size & 1)
        if i > len(buf) or name in (b"ANIM", b"ANMF", b"VP8 "):
            break
        if name == b"VP8L" and size >= 5 and buf[start] == 0x2F:
            meta = int.from_bytes(buf[start + 1:start + 5], "little")
            w, h = (meta & 16383) + 1, ((meta >> 14) & 16383) + 1
            if (w, h) != (3840, 2160):
                raise ValueError(f"Expected 3840x2160, found {w}x{h}: {path}")
            return buf
    raise ValueError(f"Expected a lossless still (VP8L): {path}")


def build(images: Path, out: Path, dual=False) -> None:
    template = HERE / "gallery.html"
    if out.resolve() == template.resolve():
        raise ValueError("The output path would overwrite gallery.html")
    head, tail = template.read_bytes().split(MARK)
    aliases = {}
    if dual:
        aliases = {"vector":"dual", "control":"dualcontrol"}
        head, tail = [part.decode().replace("Vector","Dual").replace("VECTOR","DUAL").replace("残差の向きを使用","粗格子と細格子の2方向を補正").encode() for part in (head, tail)]
    out.parent.mkdir(parents=True, exist_ok=True)
    # Keep peak memory proportional to one frame. Do not truncate a good
    # comparison while a missing or malformed asset is being diagnosed.
    tmp = tempfile.NamedTemporaryFile(dir=out.parent, prefix=".gallery-", delete=False)
    temp = Path(tmp.name)
    try:
        with tmp:
            tmp.write(head)
            for source in SOURCES:
                for i, frame in enumerate(FRAMES):
                    src = images / f"{aliases.get(source,source)}{i}.webp"
                    tag = f'<script type="application/octet-stream" id="{source}-{frame}">'
                    tmp.write(tag.encode("ascii"))
                    tmp.write(base64.b64encode(still(src)))
                    tmp.write(b"</script>\n")
            tmp.write(tail)
        temp.replace(out)
    finally:
        temp.unlink(missing_ok=True)
    print(f"{out} ({out.stat().st_size:,} bytes, {len(SOURCES)*len(FRAMES)} stills)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--images", type=Path, default=HERE / "build/ab")
    parser.add_argument("--out", type=Path, default=None)
    parser.add_argument("--dual", action="store_true")
    args = parser.parse_args()
    name = "Dual" if args.dual else "Vector"
    build(args.images, args.out or HERE.parent / f"output/Kasumi-{name}-compare.html", args.dual)
