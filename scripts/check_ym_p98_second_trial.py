"""Finite compact SU2 trial-gradient diagnostic; no Wilson sampling or gap proof."""
import numpy as np
from itertools import combinations
from check_ym_p98_cycle_quantum_stiffness import mul, exp


def qjet(x):
    r=np.linalg.norm(x);q=exp(x)
    a=np.sinc(r/np.pi)
    b=(np.cos(r)-a)/r**2 if r>1e-5 else -1/3+r*r/30
    return q,np.vstack([-a*x,a*np.eye(3)+b*np.outer(x,x)])


def grad(y,V,edges):
    Q=[qjet(z) for z in y];g=np.zeros_like(y)
    for (i,j),v in zip(edges,V):
        qi,di=Q[i];qj,dj=Q[j]
        g[i]-=np.array([mul(di[:,k],v)@qj for k in range(3)])
        g[j]-=dj.T@mul(qi,v)
    return g[1:]


def run(n,edges):
    B=np.zeros((len(edges),n))
    for k,(i,j) in enumerate(edges):B[k,i]=1;B[k,j]=-1
    b=B[:,1:];L=b.T@b;rng=np.random.default_rng(369);count=0;rat=[]
    for _ in range(8):
        z=rng.normal(size=(len(edges),3));z/=np.linalg.norm(z)
        for t in (.08,.04,.02,.01):
            V=np.array([exp(t*x) for x in z]);y=np.vstack([np.zeros((1,3)),-np.linalg.solve(L,b.T@V[:,1:])])
            g0=grad(y,V,edges);y1=y.copy();y1[1:]-=np.linalg.solve(L,g0);g1=grad(y1,V,edges)
            assert np.linalg.norm(g0)<=10*t*t;count+=1
            assert np.linalg.norm(g1)<=10*t**3;count+=1
            if np.linalg.norm(g0)>1e-12:rat.append(np.linalg.norm(g1)/np.linalg.norm(g0))
    print('graph',n,len(edges),'PASS',count,'maximum gradient reduction ratio',max(rat))
    return count

if __name__=='__main__':
    k=run(2,[(0,1)]*6)+run(8,[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]);print('PASS',k,'numerical assertions')
