"""Resumable original F8 finite-band directional Fourier receiver.
Not the native t=12 receiver, nor an untruncated continuum estimate.
"""
import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss

FIELDS=tuple(f'{observer}_{region}_{kind}' for observer in ('label','clock')
             for region in ('bulk','intrinsic') for kind in ('riemann','weyl'))


def plan(K,nr,nt,np_):
    if K<=0 or nr<1 or nt<2 or np_<4 or np_%2:raise ValueError('positive cutoff, radial/latitude nodes and even azimuth count required')
    x,w=leggauss(nr);z,v=leggauss(nt);rows=[]
    for band in range(3):
        for ir,(a,b) in enumerate(zip(x,w)):
            k=K*(band+(1+a)/2);rw=K*b*k*k/(2*(2*np.pi)**3)
            for i,(c,d) in enumerate(zip(z,v)):
                for j in range(np_):
                    phi=2*np.pi*j/np_;r=np.sqrt(1-c*c)
                    direction=[r*np.cos(phi),r*np.sin(phi),c]
                    name=f'b{band}_r{ir}_a{i}_p{j}'
                    partner=f'b{band}_r{ir}_a{nt-1-i}_p{(j+np_//2)%np_}'
                    rows.append(dict(id=name,partner=partner,k=float(k),direction=direction,weight=float(rw*d*2*np.pi/np_)))
    return rows


def rotation(direction):
    z=np.asarray(direction,float);z=z/np.linalg.norm(z)
    a=np.eye(3)[np.argmin(abs(z))];x=np.cross(z,a);x/=np.linalg.norm(x)
    return np.column_stack((x,np.cross(z,x),z))


def global_tensor(R,A):
    d=A.shape[-1];E=np.eye(d);E[1:4,1:4]=R
    return np.einsum('ai,bj,ck,dl,...ijkl->...abcd',E,E,E,E,A,optimize=True)


def integrate(rows,packets,points):
    ids={r['id'] for r in rows}
    if len(ids)!=len(rows) or set(packets)!=ids:raise ValueError('missing, duplicate or extra directional packets')
    points=np.asarray(points,float);total={};parity={};seen=set();lookup={r['id']:r for r in rows}
    for r in rows:
        key=r['id'];R=rotation(r['direction']);phase=np.exp(1j*r['k']*(points@r['direction']))*r['weight']
        for field,A in packets[key].items():
            A=global_tensor(R,A);shape=(len(points),)+(1,)*A.ndim
            total[field]=total.get(field,0)+phase.reshape(shape)*A[None]
        other=r['partner'];q=lookup[other]
        if q['partner']!=key or abs(q['k']-r['k'])>1e-12 or abs(q['weight']-r['weight'])>1e-12 or not np.allclose(np.array(q['direction'])+r['direction'],0,atol=1e-14):raise ValueError('invalid antipodal pairing')
        if key not in seen:
            for field,A in packets[key].items():
                D=global_tensor(R,A)-global_tensor(rotation(q['direction']),packets[other][field]).conj()
                parity[field]=max(parity.get(field,0),float(np.max(abs(D))))
            seen.update((key,other))
    return total,parity


def selftest():
    K=2.;rows=plan(K,2,4,8);rng=np.random.default_rng(21);A=rng.normal(size=(4,)*4)
    packets={r['id']:{'tensor':global_tensor(rotation(r['direction']).T,A)} for r in rows}
    result,parity=integrate(rows,packets,[[0,0,0]])
    exact=(3*K)**3/(6*np.pi**2)
    np.testing.assert_allclose(result['tensor'][0],exact*A,atol=1e-12,rtol=1e-12)
    assert parity['tensor']<1e-12
    weights=np.array([r['weight'] for r in rows]);directions=np.array([r['direction'] for r in rows])
    np.testing.assert_allclose(np.einsum('n,ni,nj->ij',weights,directions,directions),exact*np.eye(3)/3,atol=1e-12)
    try:integrate(rows,dict(list(packets.items())[1:]),[[0,0,0]])
    except ValueError:pass
    else:raise AssertionError('missing coverage not refused')
    packets[rows[0]['id']]['tensor']=packets[rows[0]['id']]['tensor']+1j
    _,p=integrate(rows,packets,[[0,0,0]]);assert p['tensor']>0.1
    print('PASS three-band measure, angular moments, rotated rank-four reconstruction, antipodal defect, missing-packet refusal',len(rows),flush=True)


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def atomic(p,data):
    tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n');tmp.replace(p)


def load(p):
    with np.load(p,allow_pickle=False) as f:return {k:f[k] for k in f.files}


def main():
    p=argparse.ArgumentParser();p.add_argument('phase',choices=('test','run','integrate'));p.add_argument('--work',type=Path);p.add_argument('--cutoff',type=float,default=40);p.add_argument('--radial',type=int,default=1);p.add_argument('--latitude',type=int,default=2);p.add_argument('--azimuth',type=int,default=4);p.add_argument('--max-attempts',type=int,default=1);p.add_argument('--point',nargs=3,type=float,action='append');a=p.parse_args()
    if a.phase=='test':selftest();return 0
    if a.work is None or a.max_attempts<1:p.error('work directory and positive attempt count required')
    import check_f8_original_retarded_all_sector as owner
    owner.pins();root=Path(__file__).resolve().parent;work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
    rows=plan(a.cutoff,a.radial,a.latitude,a.azimuth);manifest=work/'manifest.json'
    # One time grid across all output modes, including larger cutoffs.
    dt=min(.001,.15/(1+3*a.cutoff));shared=work/'shared_history.npz'
    identity=dict(rows=rows,source=sha(root/'check_f8_original_retarded_all_sector.py'),solver=sha(root/'check_f8_original_characteristic_response.py'),consumer=sha(root/'check_f8_original_wall_geometry_history.py'),integration=sha(Path(__file__)),cutoff=a.cutoff,dt=dt,shared_history='shared_history.npz')
    if manifest.exists() and json.loads(manifest.read_text())!=identity:raise ValueError('manifest changed; use fresh workdir')
    if not manifest.exists():atomic(manifest,identity)
    receipt=work/'progress.json';rec=json.loads(receipt.read_text()) if receipt.exists() else {};attempts=0;start=time.monotonic()
    def files(r):
        d=work/r['id'];return d,d/'source.npz',d/'characteristic_response'/'mode_0.npz',d/'characteristic_response'/'wall_mode_0.npz'
    def validated(r):
        d,sp,rp,wp=files(r);s,h,w=map(load,(sp,rp,wp));cfg=json.loads(str(s['config']))
        if str(s['identity'])!=owner.identity(cfg) or cfg['K']!=a.cutoff or not np.array_equal(s['k'],[r['k']]) or not np.allclose(s['rotation'],rotation(r['direction']),atol=1e-14):raise ValueError('source mode identity mismatch')
        from check_f8_shared_history import digest
        sh=load(shared);payload={k:v for k,v in sh.items() if k not in ('spec','payload_sha256')}
        if digest(payload)!=str(sh['payload_sha256']) or cfg.get('shared_history_digest')!=str(sh['payload_sha256']):raise ValueError('shared history linkage mismatch')
        steps=int(np.ceil((s['t'][-1]-s['t'][0])/min(dt,.15*(s['n'][1]-s['n'][0]))))
        if not np.array_equal(h['t'],np.linspace(s['t'][0],s['t'][-1],steps+1)):raise ValueError('common mode time grid mismatch')
        expected=hashlib.sha256(json.dumps(dict(source_sha=sha(sp),owner_sha=sha(root/'check_f8_original_retarded_all_sector.py'),implementation=sha(root/'check_f8_original_characteristic_response.py'),k=float(r['k']),steps=steps,zero=False),sort_keys=True).encode()).hexdigest()
        if str(h['identity'])!=expected:raise ValueError('characteristic response identity mismatch')
        if str(w['source_sha256'])!=sha(sp) or str(w['response_sha256'])!=sha(rp) or not np.array_equal(w['t'],h['t']) or len(h['state'])!=len(h['t']):raise ValueError('incomplete or mismatched response')
        if not all(len(w[k])==len(w['t']) and np.isfinite(w[k]).all() for k in FIELDS):raise ValueError('incomplete curvature packet')
        if not np.isfinite(h['outer_incoming']).all() or np.max(abs(h['outer_incoming']))!=0:raise ValueError('incoming defect')
        return w,{str(x):sha(x) for x in (sp,rp,wp)}
    if a.phase=='run':
        for r in rows:
            key=r['id'];d,sp,rp,wp=files(r);old=rec.get(key,{})
            if old.get('status')=='COMPLETE':
                if validated(r)[1]!=old['hashes']:raise ValueError('completed packet changed')
                continue
            d.mkdir(parents=True,exist_ok=True)
            cmds=[('source',[str(root/'check_f8_original_retarded_all_sector.py'),'source','--work',str(d),'--cutoff',str(a.cutoff),'--mode-k',str(r['k']),'--direction',*map(str,r['direction']),'--shared-history',str(shared)]),('response',[str(root/'check_f8_original_characteristic_response.py'),'--work',str(d),'--mode','0','--dt',str(dt)])]
            for stage,cmd in cmds:
                if stage=='source' and sp.exists():
                    s=load(sp)
                    if len(s['Q'])==len(s['t']):continue
                if attempts>=a.max_attempts:return 75
                attempts+=1;code=None
                with (d/(stage+'.log')).open('ab') as log:
                    try:code=subprocess.run([sys.executable,'-u',*cmd],stdout=log,stderr=subprocess.STDOUT,timeout=90).returncode
                    except subprocess.TimeoutExpired:pass
                rec[key]=dict(status='RETRY' if code is None else 'STAGE_COMPLETE' if code==0 else 'FAILED',stage=stage,exit_code=code);atomic(receipt,rec)
                if code!=0:return 75 if code is None else 1
            _,hashes=validated(r);rec[key]=dict(status='COMPLETE',hashes=hashes);atomic(receipt,rec)
            done=sum(v['status']=='COMPLETE' for v in rec.values());rate=attempts/max(time.monotonic()-start,1e-9)
            print('modes',done,'/',len(rows),'attempt rate',rate,'ETA attempts lower estimate',(len(rows)-done)/rate,flush=True)
        return 0
    packets={};clock=None
    for r in rows:
        w,h=validated(r)
        if rec.get(r['id'],{}).get('hashes')!=h:raise ValueError('unaccepted packet')
        if clock is None:clock=w['t']
        elif not np.array_equal(clock,w['t']):raise ValueError('common receiver clocks required')
        packets[r['id']]={k:w[k] for k in FIELDS}
    points=a.point or [[0,0,0]];out,parity=integrate(rows,packets,points)
    owner.save(work/'receiver.npz',t=clock,points=points,manifest_sha=sha(manifest),antipodal_defects=json.dumps(parity),**out)
    print('finite-band directional receiver complete; signed imaginary parts retained',parity,flush=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
