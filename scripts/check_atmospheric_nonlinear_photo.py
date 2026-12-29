"""Independent verification of the actual split, with and without photon transport."""
import argparse,json,time
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import numpy as np
from atmospheric_stability_core import StabilityReactive,Radius
from atmospheric_photo_core import PhotoReactive
from atmospheric_tail_core import RegionalTailReactive
from atmospheric_plasma_core import affordable_extent
from check_atmospheric_local_operator_controls import mesh

def exact():
    count=0
    for a,b,x,m,k,t in product(range(-2,3),range(-2,3),range(-2,3),range(1,3),[F(1,8),F(1,4)],[F(0),F(1,3),F(1,2),F(1)]):
        assert m+k*((a-x)+(b+x))==m+k*(a+b)
        assert (1-t)*a*a+t*b*b-((1-t)*a+t*b)**2==t*(1-t)*(a-b)**2
        count+=2
    rng=np.random.default_rng(369);n=0
    for i in range(500):
        cap,cap2=rng.uniform(0,1,2);H,H2=rng.choice([0.,.001,.1,.5],2);b,b2=rng.uniform(-1,1,2);m,m2=rng.uniform(1,2,2)
        f=lambda x:b*x+x*x/(2*m);g=lambda x:b2*x+x*x/(2*m2)
        x=affordable_extent(cap,H,f);y=affordable_extent(cap2,H2,g);c=max(cap,cap2);delta=abs(b-b2)*c+abs(1/m-1/m2)*c*c/2+abs(H-H2)
        assert abs(x-y)<=abs(cap-cap2)+np.sqrt(2*delta*max(m,m2))+1e-12;n+=1
    return count,n

def packetmap(a):
    out={('escape',):a.escaped}
    for tick,packets in a.queue.items():
        for i,j,k,e in packets:
            key=(tick,i,j,k);out[key]=out.get(key,0.)+e
    return out

def state_error(a,b):
    return [float(np.sum(abs(a.pop-b.pop))),float(np.linalg.norm(np.r_[a.D-b.D,a.B-b.B])),float(np.sum(abs(a.heat-b.heat)))]

def paired(nx,nz,source,seed,budget,photo=False,perturb=False):
    G,C,_=mesh(nx,nz);cls=PhotoReactive if photo else StabilityReactive
    a=cls(nx,nz,G,C,[seed],.15,budget=budget)
    b=(PhotoReactive if photo else RegionalTailReactive)(nx,nz,G,C,[seed],.15,budget=0)
    if perturb:
        x=1e-7;b.pop[seed,0]-=x;b.pop[seed,1:3]+=x;b.m=b.mass();b.heat[seed]-=.8*x
        b.D+=1e-7*C.T@np.ones(len(C));a.radius=Radius(*state_error(a,b))
    history=[];max_gauss=max_work=0.;start=time.perf_counter()
    for t,I in enumerate(source):
        r=a.step(I,t);s=b.step(I,t,certify=False) if photo else b.step(I,t)
        er=state_error(a,b)
        if a.radius is None:break
        bd=[a.radius.P,a.radius.W,a.radius.H]
        if photo:
            p,q=packetmap(a),packetmap(b);er.append(sum(abs(p.get(k,0.)-q.get(k,0.)) for k in p.keys()|q.keys()));bd.append(a.photon_radius)
        for x,y in zip(er,bd):assert x<=y+2e-12,(t,x,y)
        max_gauss=max(max_gauss,r['gauss'],s['gauss']);max_work=max(max_work,abs(r.get('radiative_work',r['combined_work'])),abs(s.get('radiative_work',s['combined_work'])))
        assert min(a.pop.ravel())>=0 and min(a.heat)>=-1e-12
        history.append(dict(tick=t,error=er,bound=bd,visits=a.diff_visits,omitted=a.certificates[-1]['skipped']))
    assert max_gauss<1e-10 and max_work<1e-10
    return dict(budget=budget,photo=photo,steps=len(history),refusal=None if a.radius else a.stability[-1],history=history,gauss=max_gauss,work=max_work,seconds=time.perf_counter()-start),a

def remote():
    G,C,_=mesh(5,5);seed=14;a=PhotoReactive(5,5,G,C,[seed],.15,budget=0,diffusion=0);b=PhotoReactive(5,5,G,C,[seed],.15,budget=0,diffusion=0,photo=False)
    I=.3*C.T@np.ones(len(C));hist=[];first=None
    for t in range(12):
        r=a.step(I,t,drift=False,certify=False);s=b.step(I,t,drift=False,certify=False)
        assert abs(r['radiative_work'])<1e-10 and r['gauss']<1e-10
        occupied=np.flatnonzero(a.pop[:,2]);control=np.flatnonzero(b.pop[:,2]);assert len(control)==1
        if len(occupied)>1 and first is None:first=t
        hist.append(dict(tick=t,nodes=len(occupied),control=len(control),pop=a.pop[:,2].tolist(),escaped=a.escaped,queue=a.phototrace[-1]['queue_energy'],work=r['radiative_work']))
    assert first==1 and hist[-1]['nodes']==36
    z=PhotoReactive(5,5,G,C,[seed],.15,budget=0,diffusion=0)
    for t in range(3):z.step(np.zeros(len(G)),t,drift=False,certify=False)
    assert not z.queue and z.escaped==0 and np.count_nonzero(z.pop[:,2])==1
    z.heat[:]=0.;z.heat[seed]=.001;impact=np.zeros(z.nv);impact[seed]=1.;old=z.combined_total();records=z.emit(4,impact)
    assert records[seed][3]==.001 and records[seed][4]>0 and abs(z.combined_total()-old)<1e-12
    return hist,a

def main():
    p=argparse.ArgumentParser();p.add_argument('--archive',action='store_true');args=p.parse_args();root=Path(__file__).resolve().parent.parent
    n,m=exact();print('Exact algebra assertions:',n,'curvature-root controls:',m,flush=True)
    rng=np.random.default_rng(369);count=0
    for nx,nz in [(2,2),(3,2),(4,3)]:
        G,C,_=mesh(nx,nz);source=rng.normal(0,.02,(6,len(G)))
        for photo in [False,True]:
            row,_=paired(nx,nz,source,0,1e-5,photo,perturb=True);assert row['steps']==6;count+=6
    G,C,_=mesh(2,2);a=StabilityReactive(2,2,G,C,[0],.15,budget=1e-4);a.heat[:]=0.;a.step(np.zeros(len(G)),0);assert a.radius is None and 'margin' in a.stability[-1]['refusal']
    hist,remote_run=remote();print('Synthetic perturbed checks:',count,'remote seeding and zero-source/thermal refusal passed',flush=True)
    if not args.archive:return
    source=np.load(root/'transverse_reduction.npz')['full_source'][:24];rows=[]
    for photo,budget in [(False,1e-4),(True,1e-6),(True,1e-5),(True,1e-4),(True,1e-3)]:
        row,a=paired(9,12,source,64,budget,photo);rows.append(row);print(photo,budget,'steps',row['steps'],'last',row['history'][-1] if row['history'] else None,'refusal',row['refusal'],flush=True)
    (root/'nonlinear_photo_results.json').write_text(json.dumps(dict(exact=n,curvature_controls=m,synthetic=count,rows=rows,remote=hist),indent=2))
    import gzip
    with gzip.open(root/'photo_remote_trace.json.gz','wt') as f:json.dump(remote_run.phototrace,f,separators=(',',':'))
    from plot_atmospheric_nonlinear_photo import plot
    plot(rows,hist,root)
if __name__=='__main__':main()
