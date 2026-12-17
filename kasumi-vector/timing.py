"""Summarize both Metal timestamps and wall-clock render/sync intervals."""
from pathlib import Path
import sys, csv, math, statistics

root = Path(sys.argv[1] if len(sys.argv) > 1 else "measurements")
limit = 1000 / 60
tours = []
everything = []


def summarize(name, rows):
    for field in ("gpu_ms", "wall_ms"):
        x = sorted(float(r[field]) for r in rows)
        if not all(math.isfinite(a) and a > 0 for a in x):
            raise ValueError("Invalid timing")
        n = len(x)
        def percentile(p):
            return x[math.ceil(n*p)-1]
        print(f"{name:12} {field:7} n={n:4d} p50={statistics.median(x):8.4f} "
              f"p95={percentile(.95):8.4f} p99={percentile(.99):8.4f} max={x[-1]:8.4f} "
              f"over_1_60s={sum(t > limit for t in x)}")


for name, length in [("tour1",1201),("tour2",1201),("tour3",1201),("film",1200),("zoom",1801)]:
    with (root / (name + ".csv")).open() as f:
        values = list(csv.DictReader(f))
    if [int(r["frame"]) for r in values] != list(range(length)):
        raise ValueError(f"Invalid frame sequence in {name}")
    summarize(name, values)
    if name.startswith("tour"):
        tours.extend(values)
    everything.extend(values)
summarize("all tours", tours)
summarize("all scenes", everything)


# Matched renderer. Do not add the comparators to the candidate total above.
with (root/'results-compare.txt').open('w') as out:
    from contextlib import redirect_stdout
    with redirect_stdout(out):
        for mode in ('tour','live','norm','vector','original'):
            combined=[]
            for i in ((1,2,3) if mode not in ('vector','original') else ('',)):
                tag=f'{mode}{i}'
                n=1201 if i else 1200
                with (root/(tag+'.csv')).open() as f:
                    rows=list(csv.DictReader(f))
                assert list(map(lambda r:int(r['frame']),rows))==list(range(n))
                if i:
                    assert (root/(tag+'-pressure.csv')).read_bytes()==(root/(mode+'1-pressure.csv')).read_bytes()
                summarize(tag,rows)
                combined.extend(rows)
            if len(combined)>1201:summarize(mode+' all',combined)
print((root/'results-compare.txt').read_text())
