"""Standalone moment/active-reaction checks; no archive required."""
import numpy as np
from fractions import Fraction as F
from itertools import product
from atmospheric_electron_energy import ElectronEnergyPhoto
from atmospheric_reaction_tube import reaction_box
from atmospheric_plasma_core import ReactiveColumn
from check_atmospheric_local_operator_controls import mesh

class Capture(ReactiveColumn):
    def after_drift(self):self.before=(self.pop.copy(),self.D.copy(),self.heat.copy())

def active_boxes():
    rng=np.random.default_rng(369);cases=events=active=0;worst=0.
    for nx,nz in [(1,1),(2,3),(3,2)]:
        G,C,_=mesh(nx,nz);nv=G.shape[1]
        for j in range(12):
            a=Capture(nx,nz,G,C,range(nv),.15);b=Capture(nx,nz,G,C,range(nv),.15)
            p=rng.uniform(.01,.15,(nv,4));p[:,0]=rng.uniform(.5,1,nv)
            D=rng.uniform(-2,2,len(G));H=rng.choice([0.,1e-5,.001,.03],nv)
            for obj,pert in [(a,0),(b,1)]:
                obj.pop=np.maximum(0,p+pert*rng.uniform(-1e-6,1e-6,p.shape));obj.D=D+pert*rng.uniform(-1e-6,1e-6,D.shape);obj.heat=np.maximum(0,H+pert*rng.uniform(-1e-6,1e-6,H.shape));obj.m=obj.mass();obj.external=-G.T@obj.D-obj.charge()
                out=obj.step(np.zeros(len(G)),0,drift=False)
                assert abs(out['work'])<1e-10 and out['gauss']<1e-10
            p0,d0,h0=a.before;p1,d1,h1=b.before
            # Independent initial coordinate radii (use a declared bound, not
            # the second trajectory to select any subsequent interval).
            eps=1e-5;assert max(np.max(abs(p0-p1)),np.max(abs(d0-d1)),np.max(abs(h0-h1)))<=eps
            pl,pu,hl,hu,x= reaction_box(.15,a.ends,a.incident,a.nodes,np.maximum(0,p0-eps),p0+eps,d0-eps,d0+eps,np.maximum(0,h0-eps),h0+eps)
            for obj in (a,b):
                assert np.all(obj.pop>=pl-1e-12) and np.all(obj.pop<=pu+1e-12) and np.all(obj.heat>=hl-1e-12) and np.all(obj.heat<=hu+1e-12)
                for (v,k,lo,hi),rec in zip(x,obj.trace[-1]['reactions']):
                    assert (v,k)==tuple(rec[:2]) and lo-1e-12<=rec[3]<=hi+1e-12,(v,k,lo,rec[3],hi)
                    active+=int(rec[3]<rec[2]-1e-12);events+=1
            worst=max(worst,float((pu-pl).sum()+(hu-hl).sum()));cases+=1
    assert active>0
    return cases,events,active,worst

def moment_run(nx,nz,source,seed,mean,photo=True,drift=True,diffusion=.15):
    G,C,_=mesh(nx,nz);a=ElectronEnergyPhoto(nx,nz,G,C,[seed],.15,seed_mean=mean,photo=photo,diffusion=diffusion)
    initial=a.combined_total();nuc=a.pop[:,[0,1,3]].sum();W=0.;hist=[]
    for t,I in enumerate(source):
        r=a.step(I,t,drift=drift);W+=a.trace[-1]['source_work']
        assert abs(a.combined_total()-initial-W)<1e-10 and abs(a.pop[:,[0,1,3]].sum()-nuc)<1e-10
        assert r['gauss']<1e-10 and abs(r['radiative_work'])<1e-10
        assert np.min(a.pop)>=0 and np.min(a.electron_energy)>=-1e-13 and np.min(a.heat)>=-1e-13
        ion=sum(x[3] for x in a.trace[-1]['reactions'] if x[1]==0);em=sum(x[3] for x in a.phototrace[-1]['emission']);gain=sum(x[-1] for x in a.energy_events if x[0]=='drift')
        hist.append(dict(t=t,e=float(a.pop[:,2].sum()),energy=float(a.electron_energy.sum()),ion=ion,emission=em,field_work=gain,occupied=int(np.count_nonzero(a.pop[:,2])),gauss=r['gauss'],work=r['radiative_work']))
    return a,hist

def main():
    import json
    from pathlib import Path
    n=0
    # Joint harmonic moment n*w/(n+w) is coordinatewise 1-Lipschitz,
    # including vacuum; exact rational product differences.
    def f(a,b):return a*b/(a+b) if a+b else F(0)
    for a,b,c,d in product(map(F,range(5)),repeat=4):
        assert abs(f(a,b)-f(c,d))<=abs(a-c)+abs(b-d);n+=1
    cases,events,active,width=active_boxes()
    from atmospheric_stability_core import StabilityReactive
    G,C,_=mesh(2,2);a=StabilityReactive(2,2,G,C,[0],.15,budget=0,diffusion=0);a.heat[:]=1e-6
    a.step(np.zeros(len(G)),0)
    assert a.radius is not None and a.stability[-1]['reaction_majorant']['method']=='active reaction box'
    G,C,_=mesh(5,5);source=np.repeat((.03*C.T@np.ones(len(C)))[None,:],12,axis=0)
    hot,h=moment_run(5,5,source,14,1.);cold,c=moment_run(5,5,source,14,0.)
    assert sum(x['ion'] for x in h)>sum(x['ion'] for x in c) and sum(x['emission'] for x in h)>sum(x['emission'] for x in c)
    zero,z=moment_run(5,5,np.zeros_like(source),14,0.,drift=False,diffusion=0.);assert not np.any(zero.electron_energy) and not zero.queue and not zero.escaped
    photon,p=moment_run(5,5,np.zeros_like(source),14,1.,drift=False,diffusion=0.);off,q=moment_run(5,5,np.zeros_like(source),14,1.,photo=False,drift=False,diffusion=0.)
    assert p[-1]['occupied']==36 and q[-1]['occupied']==1
    try:ElectronEnergyPhoto(5,5,G,C,[14],.15,budget=1e-4)
    except ValueError:pass
    else:raise AssertionError('uncertified omission admitted')
    repeat,rr=moment_run(5,5,source,14,1.);assert rr==h and np.array_equal(repeat.electron_energy,hot.electron_energy)
    result=dict(exact=n,boxes=cases,events=events,limited_or_donor_capped=active,max_box_width=width,hot=h,cold=c,photo=p,off=q,zero=z)
    print(json.dumps({k:v for k,v in result.items() if not isinstance(v,list)},indent=2));print('hot/cold ion',sum(x['ion'] for x in h),sum(x['ion'] for x in c),'emission',sum(x['emission'] for x in h),sum(x['emission'] for x in c));print('max Gauss/work',max(x['gauss'] for y in [h,c,p,q,z] for x in y),max(abs(x['work']) for y in [h,c,p,q,z] for x in y))
    return result
if __name__=='__main__':main()
