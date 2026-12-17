"""Cross-check saved presentation and pressure traces on the measured checkout."""
from pathlib import Path
from hashlib import sha256
import csv
import json
import re

root=Path("measurements")
def read(p):
    with p.open() as f:
        return list(csv.DictReader(f))
def digest(p):
    with p.open('rb') as f:
        h=sha256()
        for data in iter(lambda:f.read(2**20),b''):
            h.update(data)
        return h.hexdigest()

for session in ('display','display-hold'):
    rows=read(root/(session+'.csv'))
    assert len(rows)==1200
    for i,r in enumerate(rows):
        assert i==int(r['frame']) and abs(float(r['sim_s'])-(2.5+i/60))<1e-8
        assert r['status'] in ('presented','skipped')
        assert (r['status']=='presented')==(float(r['presented_s'])>0)
    times=[float(r['presented_s']) for r in rows if r['status']=='presented']
    gaps=[(b-a)*1000 for a,b in zip(times,times[1:])]
    assert min(gaps)>0
    fps=(len(times)-1)/(times[-1]-times[0])
    report=(root/(session+'.txt')).read_text()
    assert f'presented={len(times)} ' in report and f'{fps:.6f} fps' in report
    assert f'max={max(gaps):.4f}' in report
    # Each serialized timestamp is rounded to ns. Near 1/60 s this can flip a strict >.
    native=int(re.search(r'over_16\.667ms=(\d+)',report)[1])
    assert sum(d>1000/60+1.1e-6 for d in gaps)<=native<=sum(d>1000/60-1.1e-6 for d in gaps)
    print(session,len(times),f'{fps:.6f} fps',min(gaps),max(gaps),'over 1/60 native:',native)

for product in ('Dual','Vector'):
    app=Path('../output')/f'Kasumi-{product}.app/Contents/Resources'
    files=list(Path('build').glob('*.f32')) if product=='Dual' else []
    for path in [Path('build/optics.metallib'),Path('build/fluid.metallib'),*files]:
        assert digest(path)==digest(app/path.name)
    control='Control' if product=='Vector' else 'DualControl'
    assert digest(Path(f'build/Kasumi-{product}.bin'))==digest(Path(f'build/Kasumi-{control}.bin'))
    print(product,'application libraries and tables match, flow dump matches control')

trace=read(root/'Kasumi-Dual-pressure.csv')
assert trace==read(root/'timing/film-pressure.csv')
for i in (1,2,3):
    assert trace==read(root/f'timing/tour{i}-pressure.csv')[:len(trace)]
print(len(trace),'Dual pressure rows match film and all 3 tours')

for d in ('quality','quality-dual'):
    s=json.loads((root/d/'summary.json').read_text())
    assert s['reference_is_prism'] and s['matrix_sha256']==digest(Path("matrix.py"))
    assert s['compare_sha256']==digest(Path("compare.py"))
    for r in s['sources'].values():
        p=next(path/r['name'] for path in (Path('../output'),Path('build')) if (path/r['name']).is_file())
        assert r['sha256']==digest(p) and r['decoded_frames']==1200
    print(d,len(s['pairs']),'comparisons, file hashes match')

for p in ('pressure-audit','replay-audit','film-audit','film-guarded'):
    s=json.loads((root/(p+'.json')).read_text())
    assert s['consistent_and_all_nonlive_policies_pass']==(p!='film-audit')
    for mode,r in s['modes'].items():
        assert r['consistent']
        for name,h in r['sha256'].items():assert digest(Path(name))==h
    if p=='film-audit':
        miss=s['modes']['vector']['own_policy_failures']
        assert len(miss)==1 and (miss[0]['step'],miss[0]['cycle'])==(1288,1)
    print(p,'input hashes verified; independent violations per policy:',
          {k:len(r['own_policy_failures']) for k,r in s['modes'].items()})

fine=json.loads((root/'fine-check.json').read_text())
for name,h in fine['sha256'].items(): assert digest(Path(name))==h
print('Fine adjoint',len(fine['sha256']),'data hashes match')
