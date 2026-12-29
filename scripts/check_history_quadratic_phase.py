#!/usr/bin/env python3
"""Exact quadratic phase populations on an admitted affine history chart.
Classical F3 congruence and C3 convolution; no fine-state enumeration in acquire.
Input basis rows must be independent and the chart must describe the actual source.
"""
from itertools import product
import numpy as np


def rank(A):
    A=np.asarray(A,dtype=np.int64).copy()%3
    r=0
    for j in range(A.shape[1]):
        hits=np.flatnonzero(A[r:,j])
        if not len(hits):continue
        k=r+int(hits[0]);A[[r,k]]=A[[k,r]]
        A[r]=A[r]*A[r,j]%3
        v=A[:,j].copy();v[r]=0;A=(A-v[:,None]*A[r])%3;r+=1
    return r


def diagonalize(A):
    D=np.asarray(A,dtype=np.int64).copy()%3;n=len(D)
    assert D.shape==(n,n) and np.array_equal(D,D.T)
    T=np.eye(n,dtype=np.int64)
    def add(i,j,k):
        T[:,j]=(T[:,j]+k*T[:,i])%3
        D[:,j]=(D[:,j]+k*D[:,i])%3
        D[j,:]=(D[j,:]+k*D[i,:])%3
    for i in range(n):
        hits=np.flatnonzero(np.diag(D)[i:])
        if not len(hits):
            hits=np.argwhere(D[i:,i:])
            if not len(hits):break
            a,b=map(int,hits[0]+i);assert a!=b
            add(b,a,1);j=a
        else:j=i+int(hits[0])
        T[:,[i,j]]=T[:,[j,i]];D[:,[i,j]]=D[:,[j,i]];D[[i,j],:]=D[[j,i],:]
        for j in range(i+1,n):
            if D[i,j]:add(i,j,int(-D[i,j]*D[i,i]%3))
    assert np.array_equal(D,np.diag(np.diag(D)))
    assert rank(T)==n and np.array_equal(D,T.T@A@T%3)
    return np.diag(D),T


def value(Q,l,c,x):return int((x@Q@x+l@x+c)%3)


def acquire(base,U,Q,l,c):
    base=np.asarray(base,dtype=np.int64)%3;U=np.asarray(U,dtype=np.int64)%3
    Q=np.asarray(Q,dtype=np.int64)%3;l=np.asarray(l,dtype=np.int64)%3
    n=len(base);d=len(U)
    assert U.shape==(d,n) and rank(U)==d and Q.shape==(n,n) and np.array_equal(Q,Q.T)
    A=U@Q@U.T%3;b=U@(2*Q@base+l)%3;offset=value(Q,l,c,base)
    diag,T=diagonalize(A);linear=T.T@b%3
    # Histogram and one actual coefficient witness per attained phase.
    hist=[0,0,0];hist[offset]=1;words={offset:()}
    for a,bj in zip(diag,linear):
        nxt=[0,0,0];nw={}
        for phase,count in enumerate(hist):
            if not count:continue
            for v in range(3):
                p=int((phase+a*v*v+bj*v)%3);nxt[p]+=count
                nw.setdefault(p,words[phase]+(v,))
        hist,words=nxt,nw
    witnesses={}
    for p,w in words.items():
        t=T@np.array(w,dtype=np.int64)%3;x=(base+t@U)%3
        assert value(Q,l,c,x)==p
        witnesses[p]=x
    assert sum(hist)==3**d and set(witnesses)=={p for p,h in enumerate(hist) if h}
    # Least rank of a linear observer for this quadratic on the affine chart.
    observer_rank=rank(np.vstack((A,b.reshape(1,d))))
    return hist,witnesses,observer_rank,A,b


def collective_phase(acquired,demand,Q,l,c):
    """Consume check_collective_history_overlap.acquire's completed chart.
    Every demanded key must already be in the local joint boundary views.
    Private multiplicity is valid only for a consumer of those keys.
    """
    z,B,k,read,reopen,owners=acquired
    if len(set(demand))!=len(demand):raise ValueError('duplicate demand key')
    reads=[read(owners[key][0],key) for key in demand]
    R=np.asarray([r for a,r in reads],dtype=np.int64).reshape(len(demand),len(z))
    a=(np.asarray([a for a,r in reads],dtype=np.int64)+R@z)%3
    P=B@R.T%3;Q=np.asarray(Q,dtype=np.int64)%3;l=np.asarray(l,dtype=np.int64)%3
    A=P@Q@P.T%3;b=P@(2*Q@a+l)%3;offset=value(Q,l,c,a)
    # Reduced coefficient chart is injective even if its demand image is not.
    h,w,r,*_=acquire(np.zeros(len(B),dtype=np.int64),np.eye(len(B),dtype=np.int64),A,b,offset)
    witnesses={}
    for phase,t in w.items():
        x=reopen((z+t@B)%3)
        assert value(Q,l,c,np.asarray([x[key] for key in demand],dtype=np.int64))==phase
        witnesses[phase]=x
    return [v*3**k for v in h],witnesses,r


def main():
    rng=np.random.default_rng(369);cases=points=kernel_checks=0
    for n in range(1,6):
        for _ in range(100):
            d=int(rng.integers(0,n+1));U=rng.integers(0,3,(d,n))
            while rank(U)!=d:U=rng.integers(0,3,(d,n))
            base=rng.integers(0,3,n);Q=rng.integers(0,3,(n,n));Q=(Q+Q.T)%3
            l=rng.integers(0,3,n);c=int(rng.integers(0,3))
            h,w,r,A,b=acquire(base,U,Q,l,c);ref=[0,0,0]
            coeff=[np.array(t,dtype=np.int64) for t in product(range(3),repeat=d)]
            vals={tuple(t):value(Q,l,c,(base+t@U)%3) for t in coeff}
            for v in vals.values():ref[v]+=1
            assert h==ref
            actual={tuple(v) for v in coeff if all(vals[tuple(t)]==vals[tuple((t+v)%3)] for t in coeff)}
            predicted={tuple(v) for v in coeff if not np.any(A@v%3) and b@v%3==0}
            assert actual==predicted and len(actual)==3**(d-r)
            cases+=1;points+=len(vals);kernel_checks+=len(coeff)
    print('PASS',cases,'affine quadratics;',points,'explicit points;',kernel_checks,'translation-kernel checks')
    # Actual geometry-viewer diagonal, distinct from mod-3 quotient.
    cube=list(product((-1,0,1),repeat=3));real={};field={}
    for x in cube:
        key=tuple(v-x[-1] for v in x[:-1]);real.setdefault(key,[]).append(x)
        field.setdefault(tuple(v%3 for v in key),[]).append(x)
    assert sorted(map(len,real.values()))==[1]*12+[2]*6+[3]
    assert len(field)==9 and all(len(v)==3 for v in field.values())
    U=np.ones((1,3),dtype=np.int64);Q=np.eye(3,dtype=np.int64);l=np.zeros(3,dtype=np.int64)
    histograms=[]
    for k,members in field.items():
        h,w,r,*_=acquire(np.array([*k,0]),U,Q,l,0)
        assert set(map(tuple,w.values()))<=set(tuple(np.array(x)%3) for x in members)
        ref=[0]*3
        for x in members:ref[value(Q,l,0,np.array(x))]+=1
        assert h==ref;histograms.append(h)
    assert sum(h==[1,1,1] for h in histograms)==6
    assert sum(max(h)==3 for h in histograms)==3
    print('PASS real diagonal 19 sites; F3 diagonal 9 classes; 6 uniform phase fibres, 3 constant')
    # Source history chart: x0=x96=0, independent x1..x95, u_t=x_(t+1)-x_t.
    # Coordinate order: all 97 states, then 96 actual increments.
    n=193;d=95;base=np.zeros(n,dtype=np.int64);U=np.zeros((d,n),dtype=np.int64)
    for i in range(d):
        t=i+1;U[i,t]=1;U[i,97+t-1]=1;U[i,97+t]=2
    Q=np.zeros((n,n),dtype=np.int64);l=np.zeros(n,dtype=np.int64)
    for t in range(1,96):Q[t,t]=1
    h,w,r,*_=acquire(base,U,Q,l,0)
    ref=[1,0,0]
    for _ in range(d):ref=[ref[i]+2*ref[(i-1)%3] for i in range(3)]
    assert h==ref and r==95
    for p,x in w.items():
        assert x[0]==x[96]==0 and np.array_equal((x[1:97]-x[:96])%3,x[97:])
        assert value(Q,l,0,x)==p
    print('PASS 96-step dense consumer rank',r,'histogram',h,'; all three actual phase witnesses')
    # Radical linear term makes the nontrivial character vanish while support stays full.
    Q[95,95]=0;l[95]=1
    h,w,r,*_=acquire(base,U,Q,l,0);assert h==[3**94]*3 and r==95
    for p,x in w.items():assert np.array_equal((x[1:97]-x[:96])%3,x[97:])
    print('PASS radical linear phase: uniform',h[0],'per phase; trace (0,0), full support')
    # Integration with the existing collective receiver interface. The
    # real receiver's private fibres may remain hidden when demand is small.
    # Three chronological windows with overlapping actual coordinate IDs.
    from check_indexed_history_overlap import WindowFactor, phase_window
    from check_collective_history_overlap import acquire as acquire_collective
    fs=[WindowFactor(phase_window(a,b,g)) for a,b,g in [(0,48,{('x',0):0}),(24,72,{}),(48,96,{('x',96):0})]]
    demand=tuple(('x',t) for t in range(1,96))
    ac,why,columns=acquire_collective(fs,demand);assert why is None
    h,w,r=collective_phase(ac,demand,np.eye(95,dtype=np.int64),np.zeros(95,dtype=np.int64),0)
    assert h==ref and r==95
    for x in w.values():assert all((x[('x',t)]+x[('u',t)])%3==x[('x',t+1)] for t in range(96))
    # Keep only two demanded coordinates; both the hidden collective
    # directions and the private local directions retain multiplicity.
    demand=(('x',12),('x',84));ac,why,columns=acquire_collective(fs,demand);assert why is None and ac[2]>0
    h,w,r=collective_phase(ac,demand,np.array([[0,2],[2,0]]),np.zeros(2,dtype=np.int64),0)
    assert h==[5*3**93,2*3**93,2*3**93] and r==2
    for x in w.values():assert all((x[('x',t)]+x[('u',t)])%3==x[('x',t+1)] for t in range(96))
    print('PASS actual three-window collective interface: all 95 state demands and two-coordinate demand; private multiplicity retained')


if __name__=='__main__':main()
