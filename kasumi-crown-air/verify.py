"""Recheck study, impulse mapping and timing data. Standard library only."""
import csv
import math
from pathlib import Path
from statistics import median
from collections import defaultdict
import sys

ROOT=Path(__file__).resolve().parent
DATA=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/"data"
def require(cond,msg):
    if not cond:
        raise ValueError(msg)

def load(name,fallback=None):
    path=DATA/(name+".csv")
    if not path.exists() and fallback is not None:
        path=fallback
    with path.open() as f:
        ans=[]
        for r in csv.DictReader(f):
            for key in r:
                if key not in ("case","method","series","status") and r[key]!="":
                    r[key]=float(r[key])
                    require(math.isfinite(r[key]),f"nonfinite {key}, {name}")
            ans.append(r)
        return ans

def frames(rows,n):
    require(len(rows)==n and all(r.get("frame",r.get("step"))==i for i,r in enumerate(rows)),"frames")
    return rows

s={r["case"]:r for r in load("study")}
ref=s["coupled"]
require(len(s)==16,"missing sensitivity case")
for name,r in s.items():
    require(0<r["min_gap_um"] and r["mass_balance_error"]<1e-11 and r["step_mass_error"]<1e-11,name)
    if name not in ("isothermal","constant_rho"):
        require(r["max_internal_energy_error"]<1e-11,name)
    if name not in ("constant_rho","old_face_p"):
        require(r["max_p_change_Pa"]<1.e-6,name)
require(abs(ref["center_kPa"]-s["fine"]["center_kPa"])<.05,"refinement")
profiles=load("profiles")
require(len(profiles)==4*101*96,"profiles")
for name in ("coupled","constant_rho","rigid","isothermal"):
    rows=[r for r in profiles if r["case"]==name]
    require(len(rows)==101*96,name)
    for i,row in enumerate(rows):
        require(row["frame"]==i//96 and row["r_um"]==5*(i%96+.5),name)
        require(abs(row["h_um"]-row["upper_um"]+row["lower_um"])<2e-6,name)
        if name!="constant_rho":
            calculated=101.325*(row["rho_ratio"]*row["T_K"]/300.5-1)
            require(abs(calculated-row["gauge_kPa"])<2e-6,"EOS")
        else:
            require(row["T_K"]=="" and row["rho_ratio"]==1,"constant density")
    require(abs(rows[-96]["gauge_kPa"]-s[name]["center_kPa"])<1e-6,"center")
    print(f"{name:15} t={rows[-96]['t_us']:.6f} us  p={s[name]['center_kPa']:.6f} kPa gauge  h={s[name]['min_gap_um']:.6f} um")
pairs=load("pairs")
require(len(pairs)==13,"missing pairs")
for r in pairs:
    require(abs(100*(1-r["air_kPa"]/r["const_kPa"])-r["reduction_pct"])<1e-7,"pair")
vals=[r["reduction_pct"] for r in pairs if r["series"]=="sweep"]
require(len(vals)==9,"sweep")
print(f"Paired 3 x 3 pressure difference: {min(vals):.4f} to {max(vals):.4f} percent lower")
print(f"Standard max mass balance {ref['mass_balance_error']:.4g}, per-step internal energy {ref['max_internal_energy_error']:.4g}")
a=defaultdict(list)
for r in load("acoustic"):
    a[int(r["steps"]),r["method"]].append(r)
require(len(a)==12,"benchmark count")
for (steps,method),runs in a.items():
    require(len(runs)==7 and len({r["status"] for r in runs})==1,"benchmark mismatch")
    r=runs[0]
    if r["status"]=="ok":
        require(all(z["completed"]==steps and z["worst_accepted_Pa"]<1.e-6 for z in runs),"benchmark residual")
        print(f"{method:8} {steps:4}  C={r['initial_C']:.4f}  max_it={r['max_it']:2.0f}  total={r['face_solves']:.0f}  p={r['center_kPa']:.6f} kPa  median {median(z['elapsed_ms'] for z in runs):.4f} ms")
    else:
        print(f"{method:8} {steps:4}  {r['status']} after {int(r['completed'])} steps")
        require(method=="plain" and steps<=800,"unexpected failure")
require(abs(a[2000,"plain"][0]["center_kPa"]-a[2000,"acoustic"][0]["center_kPa"])<1.e-7,"fixed point")
summary={r["case"]:r for r in load("endpoints")}
traces=defaultdict(list)
for r in load("coupled"):
    traces[r["case"]].append(r)
require(len(summary)==9 and summary.keys()==traces.keys(),"coupling series")
for name,rows in traces.items():
    frames(rows,300)
    h=summary[name]
    require(h["peak_res"]<1e-5 and h["peak_div"]<1e-5 and h["peak_volume_error"]<1e-5,name)
    require(abs(h["source_nNs"]-h["mapped_nNs"])<=1e-7*h["source_nNs"],name)
    require(abs(h["rimR_mm"]-rows[-1]["rimR_mm"])<1e-8,name)
for scheme,label in (("air","coupled"),("constant_rho","constant_rho"),("fine_air","fine")):
    require(abs(summary[scheme]["source_nNs"]-s[label]["impulse_nNs"])<1e-7,"air coupling")
def compare(rows,name):
    for r,sample in zip(frames(rows,300),traces[name]):
        for k in ("substeps","it"):
            require(r[k]==sample[k],name+" "+k)
        for k,d in (("true_rel",1.e-11),("max_div",1.e-11),("volume",1.e-8),("time_ms",1.e-7)):
            require(abs(r[k]-sample[k])<d,name+" "+k)
        for k in ("rimR","rimH"):
            require(abs(r[k]*3-sample[k+"_mm"])<1.6e-5,name+" "+k)
compare(load("crown-v01",ROOT/"data"/"crown-v01.csv"),"original")
for l,r in (("air","no_load"),("air","constant_rho"),("split_air","split_no_load"),("no_load","original")):
    print(f"{l} minus {r}  final dR={1000*(summary[l]['rimR_mm']-summary[r]['rimR_mm']):.5f} um  dH={1000*(summary[l]['rimH_mm']-summary[r]['rimH_mm']):.5f} um")
def stats(tag,rows):
    t=sorted(r["wall_ms"] for r in rows)
    print(f"{tag:12} n={len(t):3} median={median(t):.5f} p99={t[math.ceil(.99*len(t))-1]:.5f} max={max(t):.5f} ms over_60fps_budget={sum(m>1000/60 for m in t)} max_GPU={max(r['gpu_ms'] for r in rows):.5f}")
allframes=[]
for i in range(1,4):
    stats(f"startup {i}",frames(load(f"start-{i}"),3))
    arr=frames(load(f"run4k-{i}"),300)
    compare(arr,"air")
    for j,r in enumerate(arr):
        require(r["gas_steps"]==min(2000,50*(1+j)) and r["applied_steps"]==int(j>=47)+int(j>=48),"gas steps")
        require(abs(r["applied_nNs"]-traces["air"][j]["impulse_nNs"])<1.e-8,"transfer trace")
    allframes+=arr
    stats(f"active {i}",arr)
stats("active total",allframes)
if (DATA/"film.csv").exists():
    film=load("film")
    compare(film,"air")
    for j,r in enumerate(film):
        for k in set(r)-{"wall_ms","gpu_ms","fluid_ms"}:
            require(all(r[k]==allframes[300*i+j][k] for i in range(3)),f"film {k} {j}")
    print("Capture and three timing runs agree on every non-timing CSV column.")
print("Data and regression checks passed. Timing overruns and benchmark failures are reported separately.")
