"""Joint C3 strip on original compact SU2 Wilson fields; finite diagnostic only."""
from itertools import product
import numpy as np


def mul(a,b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]

def inv(a): return a*np.array([1,-1,-1,-1])
def step(x,i,L):
    y=list(x);y[i]=(y[i]+1)%L[i];return tuple(y)

def plaq(U,r,x,i,j,L):
    return 1-mul(mul(U[(r,*x,i)],U[(r,*step(x,i,L),j)]),inv(mul(U[(r,*x,j)],U[(r,*step(x,j,L),i)])))[0]

def run(w,beta):
    rng=np.random.default_rng(369+w);L=(4,2,4,2);T=L[0];S=list(product(*(range(d) for d in L)));cols=[(0,j,0) for j in range(w)];states=list(product(range(3),repeat=w));n=len(states)
    a=rng.normal(size=(3,*L,4,3))*.3/np.sqrt(beta);r=np.linalg.norm(a,axis=-1);U=np.concatenate([np.cos(r)[...,None],a*np.sinc(r/np.pi)[...,None]],axis=-1)
    N={};V={};checks=0
    for t in range(T):
        for j,c in enumerate(cols):
            x=(t,*c)
            for k in range(3):
                v=mul(mul(U[(k,*x,3)],U[(k,*step(x,3,L),1)]),inv(U[(k,*step(x,1,L),3)]));N[k,t,j]=v;V[k,t,j]=mul(inv(v),U[(k,*x,1)])
                assert abs(1-V[k,t,j][0]-plaq(U,k,x,1,3,L))<1e-12;checks+=1
    sel={(t,*c) for t in range(T) for c in cols}
    spatial=[[] for _ in range(T)]
    for x in S:
        for j in (2,3):
            if x in sel or step(x,j,L) in sel:spatial[x[0]].append((x,1,j))
    def replace(t,g):
        for j,c in enumerate(cols):
            for k in range(3):U[(k,t,*c,1)]=mul(N[k,t,j],V[(k+g[j])%3,t,j])
    def local(t):return beta*sum(plaq(U,k,x,i,j,L) for x,i,j in spatial[t] for k in range(3))
    def seam(t):return beta*sum(plaq(U,k,(t,*c),0,1,L) for c in cols for k in range(3))
    A=np.zeros((T,n));E=np.zeros((T,n,n));F=np.zeros((T,n));zero=states[0]
    for t in range(T):
        replace(t,zero);replace((t+1)%T,zero)
        original=seam(t);ref=beta*sum(1-V[k,s,j][0] for k in range(3) for s in (t,(t+1)%T) for j in range(w))
        for i,g in enumerate(states):
            replace(t,g);A[t,i]=local(t);F[t,i]=beta*sum(plaq(U,0,(t,*c),1,3,L) for c in cols)
            for j,h in enumerate(states):
                replace((t+1)%T,h);E[t,i,j]=seam(t);assert E[t,i,j]<=3*original+12*ref+1e-10;checks+=1
        replace(t,zero);replace((t+1)%T,zero)
    # The reference plaquette sum is invariant, but the full lateral action is not separable.
    if w>=2:
        i=states.index((1,)+(0,)*(w-1));j=states.index((0,1)+(0,)*(w-2));k=states.index((1,1)+(0,)*(w-2))
        lateral=float(np.max(abs(A[:,k]-A[:,i]-A[:,j]+A[:,0])));assert lateral>1e-8;checks+=1
    else:lateral=0.
    K=[np.exp(-E[t]-A[(t+1)%T][None,:]) for t in range(T)]
    Z=np.trace(K[0]@K[1]@K[2]@K[3]);N1=np.trace(np.diag(F[0])@K[0]@K[1]@np.diag(F[2])@K[2]@K[3]);N2=np.trace(np.diag(F[0])@K[0]@K[1]@np.diag(F[2])@K[2]@np.diag(A[3])@K[3]);
    z=n1=n2=0.
    for g in product(range(n),repeat=T):
        p=np.prod([K[t][g[t],g[(t+1)%T]] for t in range(T)]);z+=p;n1+=p*F[0,g[0]]*F[2,g[2]];n2+=p*F[0,g[0]]*F[2,g[2]]*A[3,g[3]]
    assert abs(N1/Z-n1/z)<1e-10;assert abs(N2/Z-n2/z)<1e-10;checks+=2
    def diameter(M):
        a=np.log(M);return max(np.ptp(a[i]-a[j]) for i in range(n) for j in range(n))
    for t in range(T):
        B=E[t].max();d=diameter(K[t]);assert d<=2*B+1e-10;checks+=1
        for s in range(1,T):
            M=K[t].copy();bound=d
            for k in range(1,s+1):
                j=(t+k)%T;M=M@K[j];bound*=1-np.exp(-E[j].max())
            assert diameter(M)<=bound+1e-10;checks+=1
    print('width',w,'beta',beta,'joint states',n,'lateral mixed contrast',lateral,'pair',N1/Z,'score insertion',N2/Z,'checks',checks,flush=True)
    return checks

if __name__=='__main__':
    print('PASS',sum(run(w,b) for w in (1,2) for b in (2.3,20.,100.)),'finite compact source controls')
