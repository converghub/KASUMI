#!/bin/bash
# Run from a writable copy. Only replay-* outputs are replaced on subsequent runs.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build measurements
csv=measurements/probe-live.csv
raw=build/live.bin
if [[ ! -s "$raw" || ! -s "$csv" ]]; then
    csv=build/replay-input.csv
    raw=build/replay-input.bin
    make build/capture
    build/capture --bench --grid 128 --tracer 160 --solver live --trace "$csv" --dump "$raw" \
      --width 3840 --height 2160 --quality 5 --fps 60 --interval 1199 --frames 2
fi
make tables build/fluid.metallib
xcrun -sdk macosx clang++ -std=c++20 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    -fobjc-arc -mmacosx-version-min=14.0 Replay.mm -framework Metal -framework Foundation -o build/replay
build/replay "$csv" "$raw" | tee measurements/replay-device.txt
python3 - "$csv" "$raw" <<'PY'
import csv, hashlib, json, pathlib, statistics, sys
def load(name):
    with open('measurements/replay-'+name+'.csv') as f:
        return list(csv.DictReader(f))
def sha(data):
    return hashlib.sha256(data).hexdigest()
def rhs(raw):
    return memoryview(raw).cast('f')[1::2].tobytes()
def count(seq, column):
    return sum(int(row[column]) for row in seq)

raw = pathlib.Path(sys.argv[2]).read_bytes()
report = dict(hashes={f: sha(pathlib.Path(f).read_bytes()) for f in
                     [sys.argv[1], sys.argv[2], 'fluid.metal', 'build/fluid.metallib', 'Replay.mm', 'Pressure.hpp', 'Plume.hpp']},
              modes={})
timings = load('times')
src = rhs(raw)
base = None
ok = True
for name in ('live','norm','vector','lift','dual'):
    t = [row for row in timings if row['solver']==name]
    rows = load(name)
    b = rhs(pathlib.Path('build/replay-'+name+'.bin').read_bytes())
    if base is None:
        base = b
        report['rhs_sha256'] = sha(b)
        report['rhs_changed_by_second_mean_projection'] = sum(
            src[i:i+2304]!=b[i:i+2304] for i in range(0,len(b),2304))
    if len(rows) != 2698 or len(b) != 2304*len(rows) or b!=base:
        raise ValueError(name + ': RHS or count mismatch')
    if len(t)!=5 or not all(int(x['equal_to_warmup'])==1 and int(x['count'])==len(rows) for x in t):
        raise ValueError(name + ': inconsistent diagnostics or timing rows')
    v = report['modes'][name] = {c:count(rows,c) for c in
        ('iterations','halfsteps','rejected','repairs','corrections')}
    v['solves'] = len(rows)
    v['misses'] = len(rows)-count(rows,'passed')
    v['directional_misses'] = sum(abs(float(x['proj']))>5e-5 for x in rows)
    v['max_abs_proj'] = max(abs(float(x['proj'])) for x in rows)
    if name=='dual':
        v['max_abs_fine'] = max(abs(float(x['fineproj'])) for x in rows)
        ok = ok and v['max_abs_fine']<=5e-5
    v['max_rel'] = max(float(x['rel']) for x in rows)
    v['median_ms'] = {k:statistics.median(float(a[k]) for a in t) for k in
                      ('cpu_upload_ms','cpu_encode_commit_ms','gpu_ms','wall_ms')}
    v['median_gpu_us_per_case'] = 1000*v['median_ms']['gpu_ms']/len(rows)
    print(name, 'BiCGSTAB', v['iterations'], 'CG', v['repairs'], 'corrections', v['corrections'],
          'misses', v['misses'], 'median GPU ms', round(v['median_ms']['gpu_ms'],3))
    ok = ok and (name=='live' or (v['misses']==0 and v['directional_misses']==0))
pathlib.Path('measurements/replay-summary.json').write_text(json.dumps(report, indent=2)+'\n')
if not ok:
    raise SystemExit('pressure tolerance failure')
PY
