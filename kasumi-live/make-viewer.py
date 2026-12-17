"""Bundle the 12 decoded and losslessly stored 4K images into one local file."""
import base64
import json
from pathlib import Path

here = Path(__file__).resolve().parent
target = here.parent / 'output' / 'Kasumi-Live-compare.html'
frames = {}
for variant in ('prism', 'control', 'live'):
    frames[variant] = []
    for i in range(4):
        image = (here / 'build' / 'ab' / f'{variant}{i}.webp').read_bytes()
        if image[8:12] != b'WEBP' or b'VP8L' not in image[:128]:
            raise ValueError('Expected lossless WebP')
        frames[variant].append('data:image/webp;base64,' + base64.b64encode(image).decode('ascii'))
template = (here / 'compare-view.html').read_text()
target.write_text(template.replace('__DATA__', json.dumps(frames)))
print(target, target.stat().st_size)
