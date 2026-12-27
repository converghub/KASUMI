"""Paired wall time for successful corner evaluation and the general procedure.

Both calls run inside a single warmed Lean --run process. Every reply must
pass the same exact checks. The precision argument is an additive budget.
"""
import argparse
import csv
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

from check_raw_rank import suite, require, evaluate, ROOT


def jobs():
    cases = {o.name:o for o in suite()}
    for name in ("pair0_solve","third0","split4_0"):
        o = cases[name]
        for bits in (8,16):
            for query in (False,True):
                yield replace(o,name=f"{name}_{bits}_{int(query)}",query=query,eta=F(1,2**bits))


def single(proc,o,direct):
    case = replace(o,mode="solve" if direct else "full")
    line = case.request()+"\n"
    start = perf_counter_ns()
    proc.stdin.write(line)
    proc.stdin.flush()
    got = proc.stdout.readline()
    elapsed = perf_counter_ns()-start
    require(got,case.name,proc.poll())
    info = evaluate(case,got)
    require(info["branch"]==("direct" if direct else "full"),got)
    return info,elapsed


def measure(proc,o,n):
    # One untimed pair for this input. Then alternate the invocation order.
    a = single(proc,o,True)[0]
    b = single(proc,o,False)[0]
    require(a["reported"]==a["risk"]==b["risk"]<=b["reported"],o.name)
    data = []
    for i in range(n):
        pair = {}
        for direct in ((True,False) if i%2==0 else (False,True)):
            info,elapsed = single(proc,o,direct)
            require(info==(a if direct else b),o.name)
            pair[direct] = elapsed
        data.append(dict(name=o.name,trial=i+1,direct_ns=pair[True],full_ns=pair[False]))
    A = median(x["direct_ns"] for x in data)
    B = median(x["full_ns"] for x in data)
    return data,dict(name=o.name,n=o.n,eta=o.eta,queries=a["queries"],order_direct=a["degree"],
                     order_full=b["degree"],depth=b["count"],risk=a["risk"],general=b["reported"],
                     direct_ms=round(A/1e6,6),full_ms=round(B/1e6,6),speedup=round(B/A,3))


def main(cmd,dest,n,limit):
    require(n>=1,n)
    dest.mkdir(parents=True,exist_ok=True)
    proc = subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    try:
        with (dest/"timings.csv").open("w",newline="") as raw, \
             (dest/"compare.csv").open("w",newline="") as summary:
            for i,o in enumerate(jobs()):
                if o.n>limit:
                    continue
                rows,line = measure(proc,o,n)
                if i==0:
                    w = csv.DictWriter(raw,fieldnames=list(rows[0]),lineterminator="\n")
                    p = csv.DictWriter(summary,fieldnames=list(line),lineterminator="\n")
                    w.writeheader()
                    p.writeheader()
                w.writerows(rows)
                p.writerow(line)
                summary.flush()
                raw.flush()
                print(o.name,line["direct_ms"],line["full_ms"],line["speedup"],flush=True)
    finally:
        proc.stdin.close()
        require(proc.wait(timeout=30)==0,proc.returncode)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("dest",type=Path,nargs="?",default=ROOT.parent/"build"/"raw-rank-time")
    parser.add_argument("--lean",type=Path)
    parser.add_argument("--repeats",type=int,default=6)
    parser.add_argument("--max-n",type=int,choices=(2,3,4),default=4)
    opts = parser.parse_args()
    main([str(opts.lean.resolve())] if opts.lean else
         [sys.executable,"-B",str(ROOT.parent/"run.py"),"raw-rank"],
         opts.dest,opts.repeats,opts.max_n)
