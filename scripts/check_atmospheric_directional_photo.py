"""Independent comparisons of source-resolved and offset-factorized routes."""
from pathlib import Path
import json,time
from fractions import Fraction as F
from itertools import product
import numpy as np
from atmospheric_photo_core import PhotonRoutes, PhotoReactive
from atmospheric_directional_photo import DirectionalRoutes, DirectionalPhoto
from check_atmospheric_local_operator_controls import mesh

def reference(r,e):
    out={};escape=np.zeros(2)
    for s,row in enumerate(r.routes):
        for k,rr in enumerate(row):
            delivered=0.
            for dst,delay,w in rr:
                v=e[s,k]*w;out.setdefault(delay,np.zeros_like(e))[dst,k]+=v;delivered+=v
            escape[k]+=max(0.,e[s,k]-delivered)
    return out,escape

def main():
    rng=np.random.default_rng(369);count=0;err=0.;patherr=0.;exact=0
    for a,b,u,v,w in product(range(-2,3),repeat=5):
        a,b,u,v,w=map(F,(a,b,u,v,w));assert w*(a*u+b*v)==w*((a+b)*(u+v)+(a-b)*(u-v))/2;exact+=1
    for nx,nz in [(1,1),(2,3),(4,3),(9,12)]:
        for dt in [.08,.15,.4]:
            a=DirectionalRoutes(nx,nz,dt);b=PhotonRoutes(nx,nz,dt);n=(nx+1)*(nz+1)
            for s in [0,n//2,n-1]:
                for k in range(2):
                    q={(j,t):w for j,t,w in a.reopen(s,k,1.) if j>=0};r={(j,t):w for j,t,w in b.routes[s][k]};assert q.keys()==r.keys();patherr=max(patherr,max(abs(q[x]-r[x]) for x in q))
            for e in [np.zeros((n,2)),rng.random((n,2)),np.eye(n,2),rng.random((n,2))*(rng.random((n,2))<.1)]:
                x,ex=a.transfer(e);y,ey=reference(b,e);assert x.keys()==y.keys()
                for t in x:
                    err=max(err,float(np.max(abs(x[t]-y[t]))));assert np.array_equal(x[t]==0,y[t]==0)
                assert abs(sum(v.sum() for v in x.values())+ex.sum()-e.sum())<1e-12
                assert np.max(abs(ex-ey))<1e-12;count+=1
            assert max(abs(a.delay_mass[k][t]-b.delay_mass[k][t]) for k in range(2) for t in a.shells)<1e-14
    assert err<1e-13 and patherr<1e-14
    root=Path(__file__).resolve().parent.parent
    source=np.load(root/'transverse_reduction.npz')['full_source'][:24] if (root/'transverse_reduction.npz').exists() else rng.normal(0,.02,(24,237))
    G,C,_=mesh(9,12);a=DirectionalPhoto(9,12,G,C,[64],.15,budget=1e-4);b=PhotoReactive(9,12,G,C,[64],.15,budget=1e-4)
    times=[0.,0.];history=[];maxpending=0;queue_error=0.
    def bins(obj):
        out={}
        for tick,packets in obj.queue.items():
            for src,dst,k,e in packets:
                key=(tick,dst,k);out[key]=out.get(key,0.)+e
        return out
    for t,I in enumerate(source):
        st=time.perf_counter();r=a.step(I,t);times[0]+=time.perf_counter()-st
        st=time.perf_counter();s=b.step(I,t);times[1]+=time.perf_counter()-st
        errors=[float(np.max(abs(getattr(a,k)-getattr(b,k)))) for k in ['pop','D','B','heat','m']]
        assert max(errors)<1e-11 and abs(r['radiative_work'])<1e-10 and r['gauss']<1e-10
        assert a.radius is not None and b.radius is not None
        p,q=bins(a),bins(b);qe=sum(abs(p.get(k,0.)-q.get(k,0.)) for k in p.keys()|q.keys());queue_error=max(queue_error,qe);assert qe<1e-12
        pending=sum(map(len,b.queue.values()));maxpending=max(maxpending,pending)
        history.append(dict(tick=t,error=max(errors),dense=pending,aggregate=sum(map(len,a.queue.values())),gauss=r['gauss'],work=r['radiative_work']))
    # Reopen source histories for pending paths, not just receiver totals.
    replay={}
    for rec in a.phototrace:
        for src,_,_,_,_,parts,_ in rec['emission']:
            for k,e in enumerate(parts):
                if not e:continue
                for dst,delay,value in a.routes.reopen(src,k,e):
                    tick=rec['tick']+delay
                    if tick>=len(source):
                        key=(tick,dst,k);replay[key]=replay.get(key,0.)+value
    p=bins(a);replay_error=sum(abs(p.get(k,0.)-replay.get(k,0.)) for k in p.keys()|replay.keys());assert replay_error<1e-12
    G,C,_=mesh(5,5);c=DirectionalPhoto(5,5,G,C,[14],.15,budget=0,diffusion=0);d=DirectionalPhoto(5,5,G,C,[14],.15,budget=0,diffusion=0,photo=False)
    remote=[]
    for t in range(12):
        I=.3*C.T@np.ones(len(C));c.step(I,t,drift=False,certify=False);d.step(I,t,drift=False,certify=False);remote.append([int(np.count_nonzero(c.pop[:,2])),int(np.count_nonzero(d.pop[:,2]))])
    assert remote[0]==[1,1] and remote[-1]==[36,1]
    result=dict(exact=exact,route_cases=count,route_error=err,path_error=patherr,history=history,dense_route_records=sum(len(rr) for row in b.routes.routes for rr in row),offset_pairs=len(a.routes.pairs),dense_pending_max=maxpending,aggregate_pending_max=a.max_pending,times=times,remote=remote,archive=(root/'transverse_reduction.npz').exists(),delay_bins=len(a.routes.shells),queue_error=queue_error,replay_error=replay_error)
    (root/'directional_photo_results.json').write_text(json.dumps(result,indent=2));print(json.dumps({k:v for k,v in result.items() if k!='history'},indent=2));print('max coupled error',max(h['error'] for h in history))
if __name__=='__main__':main()
