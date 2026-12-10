"""Independent small-grid reference tests, no atmospheric archive needed."""
import numpy as np
from atmospheric_heterogeneous_core import LocalMaxwell
def mesh(nx,nz):
    vertices=[(x,z) for z in range(nz+1) for x in range(nx+1)]
    edges=[((x,z),(x+1,z)) for z in range(nz+1) for x in range(nx)]+[((x,z),(x,z+1)) for z in range(nz) for x in range(nx+1)]
    vi={v:i for i,v in enumerate(vertices)};ei={e:i for i,e in enumerate(edges)}
    G=np.zeros((len(edges),len(vertices)),int);C=np.zeros((nx*nz,len(edges)),int)
    for i,(a,b) in enumerate(edges):G[i,vi[a]]=-1;G[i,vi[b]]=1
    for z in range(nz):
        for x in range(nx):
            for e,s in [(((x,z),(x+1,z)),1),(((x+1,z),(x+1,z+1)),1),(((x,z+1),(x+1,z+1)),-1),(((x,z),(x,z+1)),-1)]:C[z*nx+x,ei[e]]=s
    assert not np.any(C@G)
    return G,C,ei

def main():
    rng=np.random.default_rng(369); count=0; err=0.
    for nx,nz in [(1,1),(2,3),(3,2),(4,4),(7,3)]:
        G,C,_=mesh(nx,nz); ne,nv=G.shape;nf=len(C)
        for j in range(12):
            support=np.sort(rng.choice(ne,size=min(ne,1+j),replace=False));m=np.ones(ne);m[support]=rng.uniform(.3,2.5,len(support));s=np.zeros(ne);s[support]=rng.uniform(0,2,len(support));dt=.05*(j+1);h=dt/2
            solver=LocalMaxwell(nx,nz,dt,m,support);E=rng.normal(size=ne);B=rng.normal(size=nf);I=rng.normal(size=ne)
            en,bn,r=solver.midpoint(E,B,I,s);em=np.linalg.solve(np.diag(m+h*s)+h*h*(C.T@C),m*E+h*C.T@B-I/2)
            err=max(err,float(np.linalg.norm(np.r_[en-(2*em-E),bn-(B-dt*C@em)])));assert err<1e-11
            assert np.max(abs(-G.T@(m*(en-E))-G.T@(I+r['conduction'])))<1e-11
            assert abs((en@(m*en)+bn@bn-E@(m*E)-B@B)/2+em@I+r['heat'])<1e-11
            # Replaying exactly the same step preserves signed events and values.
            a,b,q=solver.midpoint(E,B,I,s);assert np.array_equal(a,en) and np.array_equal(b,bn) and np.array_equal(q['mask'],r['mask'])
            if len(support)<ne:
                bad=s.copy();bad[np.flatnonzero(solver.outside)[0]]=1
                try:solver.midpoint(E,B,I,bad)
                except ValueError:pass
                else:raise AssertionError('undeclared support admitted')
            count+=1
    print(f'{count} independent geometry/material cases; max state discrepancy {err:.6e}; deterministic replay and support refusal passed')
if __name__=='__main__':main()
