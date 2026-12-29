"""Finite controls for calibrated all-group private collar transport.
No equilibrium sampling, donor Lean replay, or collective gap certificate.
"""
from itertools import product, combinations
from fractions import Fraction as Q
import numpy as np


def adj(x):return x.conj().swapaxes(-1,-2)
def deficit(x):return 1-np.trace(x,axis1=-2,axis2=-1).real/x.shape[-1]
def chord(x,y):return np.sum(abs(x-y)**2,axis=(-2,-1))/x.shape[-1]
def step(x,i,N):return tuple((v+(i==k))%N for k,v in enumerate(x))

def run(r,real=False):
    rng=np.random.default_rng(369+r+real);T=8;N=6
    sites=list(product(range(N),repeat=3));shape=(3,T,N,N,N,4,r,r)
    a=rng.normal(size=shape)
    if not real:a=a+1j*rng.normal(size=shape)
    u,z=np.linalg.qr(a);ph=np.diagonal(z,axis1=-2,axis2=-1);u=u*(ph/abs(ph))[...,None,:];u[...,0]*=np.linalg.det(u).conj()[...,None]
    cubes=[{(1,1,1)},{(3,1,1)}];owner={x:i for i,B in enumerate(cubes) for x in B};ed=[[],[]];ext=[]
    for x in sites:
        for i in range(1,4):
            ids={owner[y] for y in (x,step(x,i-1,N)) if y in owner};assert len(ids)<=1
            if ids:ed[next(iter(ids))].append((x,i))
            else:ext.append((x,i))
    collars=((2,3),(6,7));gaps=((0,1),(4,5));cts=set(sum(collars,()));gof={t:i for i,J in enumerate(gaps) for t in J};checks=0
    for t in cts:
        for x,i in ext:u[:,t,*x,i]=u[0,t,*x,i]
        for x in sites:
            if x not in owner:u[:,t,*x,0]=u[0,t,*x,0]
    v=u.copy()
    def eq(a,b,tol=2e-10):
        nonlocal checks
        assert np.max(abs(np.asarray(a)-np.asarray(b)))<=tol;checks+=1
    def plaq(t,x,i,j):
        y=(t,*x);L=(T,N,N,N)
        yi=tuple((w+(k==i))%n for k,(w,n) in enumerate(zip(y,L)))
        yj=tuple((w+(k==j))%n for k,(w,n) in enumerate(zip(y,L)))
        return u[:,*y,i]@u[:,*yi,j]@adj(u[:,*yj,i])@adj(u[:,*y,j])
    def seam(t,c):return sum(deficit(plaq(t,x,0,i)).sum() for x,i in ed[c])
    def total():
        z=0.
        for i,j in combinations(range(4),2):
            a=u[...,i,:,:];b=u[...,j,:,:]
            p=a@np.roll(b,-1,axis=i+1);q=b@np.roll(a,-1,axis=j+1)
            z+=deficit(p@adj(q)).sum()
        return z
    def apply(t,c,g):
        if t in gof:u[:,t]=np.roll(v[:,t],-g,axis=0)
        else:
            for x,i in ed[c]:u[:,t,*x,i]=np.roll(v[:,t,*x,i],-g,axis=0)
            for x in cubes[c]:u[:,t,*x,0]=np.roll(v[:,t,*x,0],-g,axis=0)
    base=total();keys=[('g',0),('g',1)]+[(t,c) for t in sorted(cts) for c in range(2)];label=lambda t,c:('g',gof[t]) if t in gof else (t,c);edges=[]
    for t in range(T):
        s=(t+1)%T
        if t in gof and s in gof:continue
        for c in range(2):
            arr=[]
            for d in range(3):
                u[:]=v;apply(s,c,d);arr.append(seam(t,c))
            for g,h in product(range(3),repeat=2):
                u[:]=v;apply(t,c,g);apply(s,c,h);eq(seam(t,c),arr[(h-g)%3])
            edges.append((keys.index(label(t,c)),keys.index(label(s,c)),np.array(arr)-arr[0]))
            # Actual individual mixed face: only future spatial factor replaced.
            if t in cts and s in cts:
                u[:]=v
                for x,i in ed[c]:
                    P=plaq(t,x,0,i);old=deficit(P);eq(chord(P,np.eye(r)),2*old)
                    future=v[:,s,*x,i]
                    for d in range(3):
                        u[:]=v;apply(s,c,d);new=deficit(plaq(t,x,0,i));delta=chord(future,np.roll(future,-d,axis=0))
                        assert np.all(new<=2*old+delta+1e-10);checks+=1
                        # Shared reference can be any unitary, hence in particular the actual tree reference.
                        ref=future[0];assert delta.sum()<=4*chord(future,ref).sum()+1e-10;checks+=1
                        u[:]=v
    for _ in range(10):
        u[:]=v;g=rng.integers(0,3,len(keys))
        for t,c in product(range(T),range(2)):apply(t,c,g[keys.index(label(t,c))])
        eq(total()-base,sum(e[(g[j]-g[i])%3] for i,j,e in edges),2e-8)
    # All 3^10 phase histories; compare actual seam product with integrated bridges.
    phases=np.array(list(product(range(3),repeat=len(keys))),dtype=np.int8);beta=2.3
    logp=-beta*sum(e[(phases[:,j]-phases[:,i])%3] for i,j,e in edges);p=np.exp(logp-logp.max());p/=p.sum();direct=np.zeros((3,3));np.add.at(direct,(phases[:,0],phases[:,1]),p)
    K=np.ones((3,3));delta=0.
    for ts in collars:
        left=0 if ts[0]==2 else 1;right=1-left
        for c in range(2):
            path=[keys.index(('g',left))]+[keys.index((t,c)) for t in ts]+[keys.index(('g',right))];M=np.eye(3)
            for i,j in zip(path,path[1:]):
                e=next(e for x,y,e in edges if (x,y)==(i,j));M=M@np.exp(-beta*e[(np.arange(3)[None,:]-np.arange(3)[:,None])%3])
            M/=M.max();delta+=max(np.ptp(np.log(M[i]/M[j])) for i,j in product(range(3),repeat=2));K*=M if left==0 else M.T
    K/=K.sum();eq(K,direct,1e-10);assert np.max(abs(np.log(9*K)))<=delta+1e-10;checks+=1
    print(('SO' if real else 'SU')+str(r), 'phase histories',len(phases),'checks',checks,flush=True);return checks


def arithmetic():
    n=0
    # Stage cost product: integer odd block L=b^16 and columns<=b.
    for depth in range(1,25):
        den=1;cost=1
        for m in range(depth):
            j=4+m//3;b=3+2*(m%4);L=b**(j*j);C=b
            assert C**(j*j)<=L;n+=1;den*=L;cost*=C
        assert cost**16<=den;n+=1
    # Gapless positive spectral measure dA=(1-y)^2 dy, both arcs retained.
    D=lambda j:Q(2,(j+1)*(j+2)*(j+3))
    E=lambda j:Q(24,j*(j+1)*(j+2)*(j+3)*(j+4))
    for j in range(1,101):
        J=2*j;d=D(j)+D(j+J);e=E(j)+E(j+J)
        assert 0<e/d<=Q(12,j*(j+4));n+=1
        assert e/d>=Q(12,(j+J)*(j+J+4));n+=1
    return n

if __name__=='__main__':
    a=arithmetic();b=sum(run(r,real) for r,real in ((2,False),(3,False),(3,True),(4,False)));print('PASS',a+b,'controls:',a,'exact arithmetic/gapless',b,'unitary source phase comparisons')
