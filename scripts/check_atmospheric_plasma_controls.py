"""Standalone controls for reactive Maxwell; no external archive required."""
from fractions import Fraction as F
from itertools import product
import numpy as np
from atmospheric_plasma_core import ReactiveColumn,green_block
from check_atmospheric_local_operator_controls import mesh

def main():
    rng=np.random.default_rng(369); errors=[]; bounds=[]
    for nx,nz in [(1,1),(2,3),(3,2),(4,4),(6,5)]:
        G,C,_=mesh(nx,nz); ne,nv=G.shape
        for dt in [.05,.15,.3,.5]:
            s=np.sort(rng.choice(ne,min(ne,5),replace=False));K,r=green_block(C,s,dt)
            ref=np.linalg.solve(np.eye(ne)+(dt/2)**2*C.T@C,np.eye(ne)[:,s])[s]
            err=float(np.linalg.norm(K-ref,2));assert err<=r['bound']+3e-15;errors.append(err);bounds.append(r['bound'])
    # A common original impulse train, split in time without changing total charge.
    nx,nz=3,3;G,C,_=mesh(nx,nz);ne,nv=G.shape;nodes=list(range(nv));s=np.arange(ne)
    source=rng.normal(0,.04,(12,ne)); states=[]
    for n in [1,2,4,8]:
        dt=.15/n;K,_=green_block(C,s,dt);a=ReactiveColumn(nx,nz,G,C,nodes,dt,green=K)
        init=a.total(); work=0.; heavy=a.pop[:,[0,1,3]].sum()
        for t,I in enumerate(np.repeat(source/n,n,axis=0)):
            r=a.step(I,t);work+=a.trace[-1]['source_work'];assert r['gauss']<1e-11 and abs(r['work'])<1e-11
            assert np.min(a.pop)>=-1e-12 and np.min(a.heat)>=-1e-12
        assert abs(a.total()-init-work)<1e-11 and abs(a.pop[:,[0,1,3]].sum()-heavy)<1e-11
        states.append(np.r_[a.D,a.B,a.pop.ravel(),a.heat])
    refine=[float(np.linalg.norm(a-states[-1])) for a in states[:-1]];assert refine[0]>refine[1]>refine[2]>0
    # Force a zero thermal store; all admitted events must remain affordable.
    a=ReactiveColumn(nx,nz,G,C,nodes,.15,green=green_block(C,s,.15)[0]);a.heat[:]=0.
    for t,I in enumerate(source):
        r=a.step(I,t,drift=False);assert np.min(a.heat)>=-1e-12 and abs(r['work'])<1e-11
    limited=sum(x[4]>1e-12 for rec in a.trace for x in rec['reactions']);assert limited>0
    # Two independent reaction circulations leave net populations unchanged.
    S=np.array([[-1,-1,1,2],[1,0,-1,-1],[1,-1,-1,0],[0,1,0,-1]])
    count=0
    for a,b,c,d,u,v in product(range(-1,2),repeat=6):
        q=np.array([a,b,c,d]);q2=q+u*np.array([1,0,1,0])+v*np.array([0,1,-1,1]);assert np.array_equal(S@q,S@q2);count+=1
    print('Green cases:',len(errors),'max error:',max(errors),'max bound:',max(bounds))
    print('Time refinement L2 errors:',refine,'energy-limited reaction events:',limited,'exact circulation assertions:',count)
if __name__=='__main__':main()
