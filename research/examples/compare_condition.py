#!/usr/bin/env python3
"""Paired selector timings on identical directed observations in one Lean process.

Both selectors are theorem-backed, but the wall clock and this harness are
outside the proof. Parsing and process startup are excluded. Each reported
result is checked against the input. All distinct returned pairs are also
re-injected into the posterior solver for independent endpoint checks.
"""
from pathlib import Path
import csv
import hashlib
import dataclasses
import json
import statistics
import subprocess
import sys
import tempfile

import check_condition as C

def main():
    root = C.ROOT
    folder = root.parent/'build'
    folder.mkdir(exist_ok=True)
    dest = Path(tempfile.mkdtemp(dir=folder,prefix="condition-paired."))
    print(dest,flush=True)
    fixture = {o.tag:o for o in C.suite()}
    names = ["both_swap","surd_touch","gap","cut3","cut4","long_list"]
    rounds = int(sys.argv[1]) if len(sys.argv)>1 else 6
    C.check(rounds>=1,"rounds")
    queue = [(-1,"rank","both_swap"),(-1,"half","both_swap")]
    for j in range(rounds):
        for i,name in enumerate(names[j%len(names):]+names[:j%len(names)]):
            # Rotation changes i for each named case. Every pair of trials
            # places each method first once on that case.
            pair = ["rank","half"] if i%2==0 else ["half","rank"]
            queue.extend((j,method,name) for method in pair)
    first = {name:sum(method=="half" and tag==name for _,method,tag in queue[2::2])
             for name in names}
    C.check(all(abs(2*n-rounds)<=1 for n in first.values()),"unbalanced order")
    digests = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in
               (Path(__file__),root/"check_condition.py",root/"condition.lean",root/"condition-speed.lean")}
    (dest/"inputs.json").write_text(json.dumps(digests,indent=2)+"\n")
    inputs = "".join(method+" "+fixture[name].line()+"\n" for _,method,name in queue)
    (dest/"requests.txt").write_text(inputs)
    with (dest/"results.txt").open("w") as f:
        subprocess.run([sys.executable,str(root.parent/"run.py"),"condition-speed"],input=inputs,stdout=f,text=True,
                       check=True,cwd=dest,timeout=1800)
    outputs = (dest/"results.txt").read_text().splitlines()
    C.check(len(outputs)==len(queue),"timing count")
    data, returned = [], {}
    for (j,method,name),line in zip(queue,outputs):
        tag,key,elapsed,*fields = line.split()
        C.check((tag,key)==(method,name) and int(elapsed)>0,line)
        o = C.check_pick(fixture[name],["pick_"+name,*fields])
        returned[(name,tuple(o.devices))] = o
        if j>=0:
            data.append(dict(trial=j,method=method,case=name,elapsed_ns=int(elapsed)))
    with (dest/"samples.csv").open("w",newline="") as f:
        w = csv.DictWriter(f,fieldnames=list(data[0]))
        w.writeheader()
        w.writerows(data)
    replay = [dataclasses.replace(o,tag=f"{o.tag}_{i}") for i,o in enumerate(returned.values())]
    C.replay_selected(dest,replay)
    result = {}
    for name in names:
        def median(method):
            return statistics.median(d["elapsed_ns"] for d in data if
                                     d["case"]==name and d["method"]==method)/1e6
        old, new = median("rank"),median("half")
        result[name] = dict(rank_ms=old,half_ms=new,ratio=old/new)
    report = dict(rounds=rounds,measurements=len(data),distinct_replays=len(replay),half_first=first,cases=result)
    (dest/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,sort_keys=True))


if __name__=="__main__":
    main()
