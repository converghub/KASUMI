"""Validate all records, replay historical witnesses, and rerun a portable FFT."""
import argparse
from collections import Counter,defaultdict
import csv
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
from statistics import median
import numpy as np
from cascade_band import ROOT,CAP,EPS,compile_lib,require,Solver,CheckedStep,check
from cascade_band_bench import CASES,digest
from cascade_band_integer import report
from cascade_band_work import exact_work,compile_work
from cascade_adaptive import (FastCertificate,compile_adaptive,accept,signed_report,blend_report,
                              choose,Features)
from cascade_adaptive_bench import (HOLDOUT,POLICIES,make_step,prior_hash,prior_rows,sources)
from cascade_adaptive_test import table


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def gate(dest):
    meta=json.loads((dest/'benchmark/configuration.json').read_text())
    require(meta['sha256']==sources() and meta['pressure_archive']==prior_hash())
    require(meta['eps']==EPS and meta['cap']==CAP)
    rows=list(map(json.loads,(dest/'benchmark/pressure.jsonl').read_text().splitlines()))
    archived=read(dest/'benchmark/pressure.csv')
    require(len(rows)==len(archived))
    for r,s in zip(rows,archived):
        require(all(s[k]==str(v) for k,v in r.items()),'CSV not identical to JSONL')
    prior=prior_rows()
    rejected={(c,t,m) for (c,t,m),v in prior.items() if v['status']!='ok'}
    audit=read(dest/'audit/failure_audit.csv')
    require(len(rejected)==len(audit)==32 and len(prior)==694)
    require(rejected=={(r['case'],int(r['frame']),r['method']) for r in audit})
    for row in audit:
        require(row['archive_sha256']==meta['pressure_archive'] and row['replay_code']=='1')
        require(float(row['legacy_residual'])==float(row['replay_residual'])>EPS)
        require(float(row['replay_iterations'])==CAP)
        for ctrl in ('same_problem','A','B'):
            require(row[ctrl+'_code']=='0' and float(row[ctrl+'_max_check'])<=EPS)
    indexed={(r['case'],r['frame'],r['policy']):r for r in rows}
    cases={c.name:c for c in CASES+HOLDOUT}
    expected=set()
    for c in CASES+HOLDOUT:
        keys=set(POLICIES) if c in CASES else {'adaptive','one_worker','strip_mg'}
        if c in CASES and c.mode in ('layers','diffuse'):
            keys.remove('scalar')
        expected.update((c.name,t,k) for t in range(c.steps) for k in keys)
    require(len(indexed)==len(rows)==len(expected) and set(indexed)==expected,'missing attempts')
    created=set()
    for r in rows:
        c=cases[r['case']]
        require(r['suite']==('original' if c in CASES else 'holdout'))
        method=POLICIES[r['policy']][0] or choose(c.shape,c.w,
            Features(**{k:r[k] for k in Features.__annotations__}))
        require(method==r['method'],'method rule')
        token=(c.name,r['policy'],method)
        require(r['fresh']==int(token not in created))
        created.add(token)
        require(r['code']==0 and r['status']=='ok' and 0<=r['its']<=CAP)
        for name in ('independent_face','independent_residual','independent_equation','defect','equation_upper'):
            require(0<=Q(r[name])<=Q(EPS),'acceptance gate',name,r)
        require(r['total_ms']>=r['certified_ms']>=r['selected_ms']>=r['wall_ms']>0)
        require(r['total_ms']>=r['wall_ms']+r['verify_ms']+r['numpy_ms']+r['generate_ms'])
        if r['policy']!='scalar':
            lo,hi=Q(r['signed_error_lower']),Q(r['signed_error_upper'])
            require(lo<=hi and 0<=Q(r['pressure_gap_lower'])<=Q(r['pressure_gap_upper']))
            require(r['sign']==('positive' if lo>0 else 'negative' if hi<0 else 'undetermined'))
            require(0<=Q(r['beta'])<=1)
            require(Q(r['blended_pressure_upper'])<=Q(r['pressure_energy_upper']))
            require(Q(r['blended_flux_upper'])<=Q(r['stored_flux_upper']))
        if r['policy'] in ('one_worker','scalar'):
            a=indexed[c.name,r['frame'],'adaptive']
            fields=('state_sha256','witness_sha256','bins_sha256','method','defect','its')
            if r['policy']=='one_worker':
                fields+=('sign','beta','extended_sha256','blended_pressure_upper','blended_flux_upper')
            require(all(a[k]==r[k] for k in fields))
    require(sum(r['its'] for r in rows if r['policy']=='adaptive')<=CAP)
    return rows,indexed


def aggregate(dest,rows,index):
    selected=[r for r in rows if r['policy']=='adaptive']
    summary=[]
    for c in CASES+HOLDOUT:
        group=[r for r in selected if r['case']==c.name]
        warm=[r for r in group if not r['fresh']]
        values=dict(suite=group[0]['suite'],case=c.name,steps=c.steps,methods='/'.join(r['method'] for r in group),
                    cold=sum(r['fresh'] for r in group),warm=len(warm),iterations=sum(r['its'] for r in group),
                    peak=max(r['its'] for r in group),positive=sum(r['sign']=='positive' for r in group),
                    negative=sum(r['sign']=='negative' for r in group),
                    undecided=sum(r['sign']=='undetermined' for r in group),
                    max_equation=max((r['equation_upper'] for r in group),key=Q),
                    max_energy=max((r['pressure_energy_upper'] for r in group),key=Q),
                    max_blended=max((r['blended_pressure_upper'] for r in group),key=Q),
                    improved=sum(Q(r['beta'])>0 for r in group))
        for k in ('selection_ms','setup_ms','wall_ms','restore_ms','check_ms','selected_ms',
                  'generate_ms','verify_ms','certified_ms','numpy_ms','total_ms','cpu_ms'):
            values['all_'+k]=median(r[k] for r in group)
            values['reuse_'+k]=median(r[k] for r in warm) if warm else ''
        for policy in POLICIES:
            if policy=='adaptive':
                continue
            pairs=[(r,index[c.name,r['frame'],policy]) for r in warm if (c.name,r['frame'],policy) in index]
            for k in ('selected_ms','verify_ms','certified_ms','total_ms'):
                values[policy+'_paired_'+k]=median(b[k]/a[k] for a,b in pairs) if pairs else ''
        summary.append(values)
    table(dest/'summary.csv',summary)
    comparison=[]
    totals=[]
    for suite in ('original','holdout'):
        group=[r for r in selected if r['suite']==suite]
        totals.append(dict(suite=suite,cases=len(set(r['case'] for r in group)),steps=len(group),
                iterations=sum(r['its'] for r in group),peak=max(r['its'] for r in group),
                fresh=sum(r['fresh'] for r in group),positive=sum(r['sign']=='positive' for r in group),
                negative=sum(r['sign']=='negative' for r in group),
                undecided=sum(r['sign']=='undetermined' for r in group),
                improved=sum(Q(r['beta'])>0 for r in group),
                color_better=sum(Q(r['color_lower'])>Q(r['unit_lower']) for r in group),
                max_equation=max((r['equation_upper'] for r in group),key=Q),
                max_energy=max((r['pressure_energy_upper'] for r in group),key=Q),
                max_blended=max((r['blended_pressure_upper'] for r in group),key=Q),
                max_flux=max((r['blended_flux_upper'] for r in group),key=Q),
                **{'sum_'+k:sum(r[k] for r in group) for k in
                   ('selected_ms','verify_ms','certified_ms','total_ms','cpu_ms')}))
        for policy in POLICIES:
            if policy=='adaptive':
                continue
            pairs=[(r,index[r['case'],r['frame'],policy]) for r in group if (r['case'],r['frame'],policy) in index]
            if not pairs:
                continue
            detail=dict(suite=suite,comparator=policy,n=len(pairs),
                        wins=sum(a['total_ms']<b['total_ms'] for a,b in pairs))
            for k in ('selected_ms','generate_ms','verify_ms','certified_ms','total_ms','cpu_ms'):
                a=sum(x[k] for x,y in pairs)
                b=sum(y[k] for x,y in pairs)
                detail['adaptive_'+k]=a
                detail['comparator_'+k]=b
                detail['ratio_'+k]=b/a
                detail['paired_'+k]=median(y[k]/x[k] for x,y in pairs)
            comparison.append(detail)
    table(dest/'comparison.csv',comparison)
    # The old default already had a good first choice on these data. Do
    # not equate the 32 failed controls with failures of its controller.
    previous=[]
    archives=prior_rows()
    for c in CASES:
        first=CheckedStep(None,c.shape,c.w,c.contrast,c.storage,layers=c.profiles()).order[0]
        for t in range(c.steps):
            prior=archives[c.name,t,first]
            a=index[c.name,t,'adaptive']
            require(prior['input_sha256']==a['input_sha256'])
            previous.append(dict(case=c.name,frame=t,former=first,former_status=prior['status'],
                                 former_iterations=prior['its'],selected=a['method'],iterations=a['its']))
    table(dest/'previous_rule.csv',previous)
    (dest/'totals.json').write_text(json.dumps(totals,indent=2)+'\n')
    print('checked',len(rows),'records, aggregate',totals,flush=True)


def historical(dest,lib,ints,work):
    old=ROOT/'build/band'
    by_key=defaultdict(list)
    vals={}
    for r in read(old/'certificates.csv'):
        by_key[r['case'],int(r['frame']),r['method']].append(r)
    for r in read(old/'signed_work.csv'):
        vals[r['case'],int(r['frame']),r['method'],r['lift']]=r
    cases={c.name:c for c in CASES}
    result=[]
    for (name,t,method),entries in by_key.items():
        c=cases[name]
        data=c.data(t)
        obj=Solver(lib,c.shape,c.w,c.contrast,c.storage,method,layers=c.profiles())
        require(obj.solve(data)['code']==0)
        check(data,obj.p,obj.f)
        stamp=digest(*data)
        state=digest(obj.p,obj.f)
        mid=1000 if c.mode=='three' else 1
        functional=exact_work(work,data,obj.p,obj.f,c.contrast,mid)
        for r in entries:
            oldwork=vals[name,t,method,r['lift']]
            require(r['input_sha256']==stamp and r['state_sha256']==state)
            mode=r['lift']
            proof=FastCertificate(ints,c.shape,c.contrast,'spread' if mode=='support' else mode,
                                  middle=mid,workers=5)
            proof.generate(data,obj.p,obj.f,obj.seed() if mode=='support' else None)
            _,b=proof.verify(data,obj.p,obj.f)
            accept(b)
            require(r['witness_sha256']==digest(proof.h) and r['bins_sha256']==digest(proof.log))
            require(all(str(v)==r[k] for k,v in report(b).items()),'enclosure mismatch',r)
            w=proof.work
            require(w['linear']<=functional['rounding']<=w['rounding_upper'])
            require(Q(oldwork['signed_error_lower'])<=w['hi'] and
                    w['lo']<=Q(oldwork['signed_error_upper']),'disjoint intervals')
            result.append(dict(case=name,frame=t,method=method,lift=mode,match=1,
                               energy_before=r['pressure_energy_upper'],old_sign=oldwork['sign'],
                               **blend_report(proof.blend),**signed_report(w)))
            proof.close()
        obj.close()
    require(len(result)==166)
    table(dest/'historical.csv',result)
    print('historical',len(result),'proofs, all original witness and bin bytes identical',
          'old signs',dict(Counter(r['old_sign'] for r in result)),
          'new signs',dict(Counter(r['sign'] for r in result)),flush=True)


def rerun(dest,ints,index,portable=False):
    lib=compile_lib(dest,portable=portable)
    log=[]
    blends=[]
    for c in CASES+HOLDOUT:
        plan=make_step(lib,ints,c,'adaptive')
        for t in range(c.steps):
            a=index[c.name,t,'adaptive']
            data=c.data(t)
            obj,proof,b,r=plan.solve(data)
            hashes=dict(state_sha256=digest(obj.p,obj.f),witness_sha256=digest(proof.h),
                        bins_sha256=digest(proof.log),extended_sha256=digest(proof.var))
            require(a['input_sha256']==digest(*data) and r['method']==a['method'])
            matched=all(a[k]==w for k,w in hashes.items())
            if not portable:
                require(matched and all(a[k]==r[k] for k in
                        ('its','defect','sign','beta','blended_pressure_upper','blended_flux_upper')))
                if np.all(data[1]>0):
                    reaction=FastCertificate(ints,c.shape,c.contrast,'reaction',middle=r['middle'])
                    reaction.generate(data,obj.p,obj.f)
                    _,alt=reaction.verify(data,obj.p,obj.f)
                    accept(alt)
                    e=report(alt)['pressure_energy_upper']
                    eb=Q(r['blended_pressure_upper'])
                    e0=Q(r['pressure_energy_upper'])
                    require(eb<=min(e0,Q(e)) and eb<=Q(r['reaction_upper'])<=Q(e),
                            'blend exceeded better endpoint',c.name,t)
                    blends.append(dict(case=c.name,frame=t,beta=r['beta'],face=r['pressure_energy_upper'],
                                      reaction=e,blended=r['blended_pressure_upper'],
                                      face_ratio=float(e0/eb),best_endpoint_ratio=float(min(e0,Q(e))/eb)))
                    reaction.close()
            log.append(dict(case=c.name,frame=t,method=r['method'],iterations=r['its'],
                            max_equation=r['equation_upper'],sign=r['sign'],native_sign=a['sign'],
                            matched=int(matched),**hashes))
        plan.close()
    tag='portable' if portable else 'native'
    if blends:
        table(dest/'blends.csv',blends)
    table(dest/(tag+'.csv'),log)
    print(tag,len(log),'passed, iterations',sum(r['iterations'] for r in log),
          'changed work signs',sum(r['sign']!=r['native_sign'] for r in log),flush=True)
    return lib


def run(dest):
    rows,index=gate(dest)
    aggregate(dest,rows,index)
    root=dest/'replay'
    ints=compile_adaptive(root)
    work=compile_work(root)
    lib=rerun(root,ints,index)
    historical(root,lib,ints,work)
    rerun(root,ints,index,True)
    require('PASS' in (dest/'validation/tests.log').read_text())
    require('ASan/UBSan:' in (dest/'validation/sanitizer.log').read_text())
    files=sorted(ROOT.glob('cascade_adaptive*'))+list(sorted(dest.glob('*.csv')))+[dest/'totals.json']
    files+=[ROOT/n for n in sources()]
    files+=[ROOT/n for n in ('run_grid.py','cascade_band_exact.py',
                             'cascade_band_certify.py')]
    for folder in ('benchmark','validation','audit','replay'):
        files+=[p for p in sorted((dest/folder).iterdir())
                if p.suffix in ('.csv','.json','.jsonl','.log','.npz') and p.name!='check.log']
    files+=[ROOT/'build/band'/name for name in ('pressure.csv','certificates.csv','signed_work.csv')]
    hashes={str(p.resolve().relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    (dest/'manifest.json').write_text(json.dumps(hashes,indent=2,sort_keys=True)+'\n')
    print('verified',len(hashes),'source and evidence hashes',flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('dest',type=Path)
    run(ap.parse_args().dest)
