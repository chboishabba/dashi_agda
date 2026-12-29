#!/usr/bin/env python3
"""Joint quadratic phases on an exact F3 coefficient chart.
Reuse the single-phase congruence owner. Count by projective dual lines;
reopen by exact prefix self-reduction or independent-block convolution.
"""
from itertools import product
import numpy as np
from check_history_quadratic_phase import rank, diagonalize
from check_indexed_history_overlap import solve


class Deferred(Exception): pass


def compress(A,b,c,cap):
    m,n=b.shape
    rows=np.column_stack((A.reshape(m,n*n),b))%3
    chosen=[]
    for i in range(m):
        if rank(rows[chosen+[i]])>len(chosen): chosen.append(i)
    r=len(chosen)
    if 3**r>cap: raise Deferred('independent polynomial image exceeds cap')
    C=np.array([solve(rows[chosen].T,row,r)[0] for row in rows],dtype=np.int64).reshape(m,r)
    assert np.array_equal(C@rows[chosen]%3,rows)
    return A[chosen],b[chosen],C,c%3


def axis_hist(A,b):
    d,T=diagonalize(A); h=[1,0,0]
    for a,v in zip(d,T.T@b%3):
        t=[0,0,0]
        for i in range(3):
            for x in range(3): t[(i+int(a*x*x+v*x))%3]+=h[i]
        h=t
    return h


def counts(A,b,c,cap=27):
    A=np.asarray(A,dtype=np.int64)%3;b=np.asarray(b,dtype=np.int64)%3;c=np.asarray(c,dtype=np.int64)%3
    m,n=b.shape
    assert A.shape==(m,n,n) and c.shape==(m,) and np.array_equal(A,A.transpose(0,2,1))
    D,e,C,offset=compress(A,b,c,cap);r=len(D);mass=3**n
    values=list(product(range(3),repeat=r));totals=[mass]*len(values);lines=0
    for s in values:
        if next((v for v in s if v),0)!=1:continue
        v=np.array(s,dtype=np.int64);h=axis_hist(np.tensordot(v,D,axes=1)%3,v@e%3);lines+=1
        for i,y in enumerate(values):totals[i]+=3*h[sum(a*b for a,b in zip(s,y))%3]-mass
    out={}
    for y,total in zip(values,totals):
        k,rem=divmod(total,3**r);assert not rem and k>=0
        if k:
            key=tuple((offset+C@np.asarray(y,dtype=np.int64))%3)
            assert key not in out;out[key]=k
    assert sum(out.values())==mass
    return out,lines,r


def phase(A,b,c,x):return tuple((np.einsum('i,kij,j->k',x,A,x)+b@x+c)%3)


def observer_rank(A,b):
    m,n=b.shape
    return rank(np.vstack((A.reshape(m*n,n),b)))


def reopen(A,b,c,target,cap=27):
    target=tuple(target);m,n=b.shape
    if not counts(A,b,c,cap)[0].get(target):return None
    AA=A.copy();bb=b.copy();cc=c.copy();word=[]
    for _ in range(n):
        for t in range(3):
            k=(cc+AA[:,0,0]*t*t+bb[:,0]*t)%3
            l=(bb[:,1:]+2*t*AA[:,0,1:])%3
            D=AA[:,1:,1:]
            if counts(D,l,k,cap)[0].get(target):
                word.append(t);AA,bb,cc=D,l,k;break
        else:raise AssertionError('lost positive prefix')
    x=np.array(word,dtype=np.int64);assert phase(A,b,c,x)==target
    return x


def components(A):
    n=A.shape[1];remain=set(range(n));out=[];adj=np.any(A%3,axis=0)
    while remain:
        q=[min(remain)];remain.remove(q[0])
        for i in q:
            new=sorted(remain.intersection(np.flatnonzero(adj[i])))
            q.extend(new);remain.difference_update(new)
        out.append(q)
    return out


def block_counts(A,b,c,cap=27):
    compress(A,b,c,cap) # global budget before any enumeration
    m,n=b.shape;hist={tuple(c%3):1};words={tuple(c%3):np.zeros(n,dtype=np.int64)};blocks=components(A)
    for ids in blocks:
        D=A[:,ids][:,:,ids];e=b[:,ids];z=np.zeros(m,dtype=np.int64)
        h,_,_=counts(D,e,z,cap);w={p:reopen(D,e,z,p,cap) for p in h};new={};nw={}
        for a,na in hist.items():
            for v,nv in h.items():
                p=tuple((x+y)%3 for x,y in zip(a,v));new[p]=new.get(p,0)+na*nv
                if p not in nw:
                    nw[p]=words[a].copy();nw[p][ids]=w[v]
        hist,words=new,nw
    assert sum(hist.values())==3**n
    assert all(phase(A,b,c,x)==p for p,x in words.items())
    return hist,words,blocks


def collective_chart(acquired,demand,A,b,c):
    """Pull back through actual shared-coordinate reads; retain private mass."""
    z,B,k,read,source,owners=acquired
    assert len(set(demand))==len(demand)
    reads=[read(owners[key][0],key) for key in demand]
    R=np.asarray([r for a,r in reads],dtype=np.int64).reshape(len(demand),len(z))
    a=(np.asarray([a for a,r in reads],dtype=np.int64)+R@z)%3
    P=B@R.T%3
    D=np.array([P@q@P.T%3 for q in A]);e=np.array([P@(2*q@a+v)%3 for q,v in zip(A,b)])
    offset=np.array(phase(A,b,c,a),dtype=np.int64)
    h,lines,r=counts(D,e,offset)
    def lift(x):
        fibre=solve(P.T,(x-a)%3,len(B))
        if fibre is None:return None
        t=fibre[0];out=source((z+t@B)%3)
        assert tuple(out[key] for key in demand)==tuple(x)
        assert phase(D,e,offset,t)==phase(A,b,c,x)
        return out
    return {p:v*3**k for p,v in h.items()},lift


def explicit(A,b,c):
    h={}
    for x in product(range(3),repeat=b.shape[1]):
        p=phase(A,b,c,np.array(x,dtype=np.int64));h[p]=h.get(p,0)+1
    return h


def main():
    rng=np.random.default_rng(369);cases=points=witnesses=kernel_checks=0
    for n in range(0,5):
        for _ in range(40):
            m=int(rng.integers(1,4));A=rng.integers(0,3,(m,n,n));A=(A+A.transpose(0,2,1))%3
            b=rng.integers(0,3,(m,n));c=rng.integers(0,3,m)
            h,_,_=counts(A,b,c);ref=explicit(A,b,c);assert h==ref
            h2,w,_=block_counts(A,b,c);assert h2==ref and set(w)==set(ref)
            coeff=[np.array(t,dtype=np.int64) for t in product(range(3),repeat=n)]
            vals={tuple(t):phase(A,b,c,t) for t in coeff}
            actual={tuple(v) for v in coeff if all(vals[tuple(t)]==vals[tuple((t+v)%3)] for t in coeff)}
            predicted={tuple(v) for v in coeff if not np.any(A@v%3) and not np.any(b@v%3)}
            assert actual==predicted and len(actual)==3**(n-observer_rank(A,b))
            cases+=1;points+=3**n;witnesses+=len(w);kernel_checks+=len(coeff)
    print('PASS',cases,'joint systems;',points,'explicit points;',witnesses,'joint witnesses;',kernel_checks,'common-kernel checks',flush=True)
    # Original rank-nine carrier: two independent nonlinear phases, third
    # either their sum or sum+1. All pair marginals are identical.
    n=9;A=np.zeros((3,n,n),dtype=np.int64);b=np.zeros((3,n),dtype=np.int64);c=np.zeros(3,dtype=np.int64)
    A[0,1,1]=A[1,4,4]=1;b[0,0]=b[1,3]=1;A[2]=A[0]+A[1];b[2]=b[0]+b[1]
    h,lines,r=counts(A,b,c,9);assert r==2 and lines==4 and len(h)==9
    assert all(v==3**7 and p[2]==(p[0]+p[1])%3 for p,v in h.items())
    assert observer_rank(A,b)==4 and h==explicit(A,b,c)
    c[2]=1;g,_,_=counts(A,b,c,9);assert not set(h)&set(g) and g==explicit(A,b,c)
    # Full mixed Fourier direction: a+b-c is constant 0 vs -1.
    def mixed(H):
        return tuple(sum(v for p,v in H.items() if (p[0]+p[1]-p[2])%3==t) for t in range(3))
    assert mixed(h)==(3**9,0,0) and mixed(g)==(0,0,3**9)
    for i,j in [(0,1),(0,2),(1,2)]:
        for a,bv in product(range(3),repeat=2):assert sum(v for p,v in h.items() if (p[i],p[j])==(a,bv))==sum(v for p,v in g.items() if (p[i],p[j])==(a,bv))==3**7
    try:counts(A,b,c,8)
    except Deferred:pass
    else:raise AssertionError('cap accepted')
    print('PASS rank-nine: 19683 addresses, disjoint nine-cell phase supports, equal pair marginals, 4 dual lines',flush=True)
    # 95 free chronological states, coupled quadratic blocks across three
    # phase consumers. Recover every populated bin without history enumeration.
    n=95;A=np.zeros((3,n,n),dtype=np.int64);b=np.zeros((3,n),dtype=np.int64);c=np.array([0,1,2])
    for i in range(n):A[i%3,i,i]=1
    for i in range(0,n-1,3):A[(i+1)%3,i,i+1]=A[(i+1)%3,i+1,i]=2
    h,w,blocks=block_counts(A,b,c);g,lines,r=counts(A,b,c);assert h==g and len(h)==27 and r==3
    assert observer_rank(A,b)==95
    for p,x in w.items():
        states=np.concatenate(([0],x,[0]));u=np.diff(states)%3
        assert len(u)==96 and np.array_equal((states[:-1]+u)%3,states[1:]) and phase(A,b,c,x)==p
    print('PASS 96 steps:',sum(h.values()),'histories;',len(w),'joint witnesses;',len(blocks),'blocks;',lines,'global dual lines',flush=True)
    # Actual collective interface, not only the independent state chart.
    from check_indexed_history_overlap import WindowFactor, phase_window
    from check_collective_history_overlap import acquire as collective
    fs=[WindowFactor(phase_window(a,bv,g)) for a,bv,g in [(0,48,{('x',0):0}),(24,72,{}),(48,96,{('x',96):0})]]
    demand=tuple(('x',t) for t in range(1,96))
    ac,why,_=collective(fs,demand);assert why is None
    g,lift=collective_chart(ac,demand,A,b,c);assert g==h
    for p,x in w.items():
        src=lift(x);assert src is not None
        assert all((src[('x',t)]+src[('u',t)])%3==src[('x',t+1)] for t in range(96))
    demand=(('x',12),('x',84));ac,why,_=collective(fs,demand);assert why is None and ac[2]>0
    E=np.zeros((3,2,2),dtype=np.int64);E[2,0,1]=E[2,1,0]=2
    f=np.array([[1,0],[0,1],[0,0]]);o=np.zeros(3,dtype=np.int64)
    g,lift=collective_chart(ac,demand,E,f,o)
    assert g=={(a,bv,a*bv%3):3**93 for a,bv in product(range(3),repeat=2)}
    for a,bv in product(range(3),repeat=2):assert lift(np.array([a,bv])) is not None
    print('PASS actual three-window interface, 27 full-demand and 9 private-multiplicity lifts',flush=True)
    # A dense rechart preserves the population but not coordinate incidence.
    n=24;D=np.zeros((3,n,n),dtype=np.int64);b=np.zeros((3,n),dtype=np.int64);c=np.zeros(3,dtype=np.int64)
    for i in range(n):D[i%3,i,i]=1
    T=rng.integers(0,3,(n,n))
    while rank(T)!=n:T=rng.integers(0,3,(n,n))
    A=np.array([T.T@q@T%3 for q in D]);h,_,_=counts(A,b,c);g,_,_=counts(D,b,c);assert h==g
    p=(2,1,0);x=reopen(A,b,c,p);assert x is not None and phase(A,b,c,x)==p
    print('PASS dense 24-coordinate rechart; exact positive-prefix witness',flush=True)


if __name__=='__main__':main()
