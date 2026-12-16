#!/usr/bin/env python3
"""Guarded future observations on finite tagged F3 affine charts.
Exact affine domain keys, masked quadratic features, actual action words.
Reference specialization; not a general guard or historical stage evaluator.
"""
from itertools import product
import numpy as np


def rref(A, n):
    A=np.asarray(A,dtype=np.int64).reshape(-1,n+1).copy()%3
    k=0
    for j in range(n):
        hits=np.flatnonzero(A[k:,j])
        if not len(hits):continue
        i=k+int(hits[0]);A[[i,k]]=A[[k,i]];A[k]=A[k]*A[k,j]%3
        v=A[:,j].copy();v[k]=0;A=(A-v[:,None]*A[k])%3;k+=1
    if np.any(A[k:,-1]):return None
    return tuple(tuple(map(int,row)) for row in A[:k])


def rank(rows,n):
    return len(rref([tuple(row)+(0,) for row in rows],n))


def domain_pull(D, M, c, G):
    n=M.shape[1];d=M.shape[0]
    R=np.asarray(D,dtype=np.int64).reshape(-1,d+1)
    return rref([*G,*np.column_stack((R[:,:d]@M,R[:,d]-R[:,:d]@c))],n)


def pull(q,M,c):
    A,b,k=q
    return M.T@A@M%3,M.T@(b+2*A@c)%3,int((c@A@c+b@c+k)%3)


def inside(D,x):return all(sum(a*b for a,b in zip(row[:-1],x))%3==row[-1] for row in D)


def val(q,x):
    A,b,k=q;return int((x@A@x+b@x+k)%3)


def closure(dims,queries,actions):
    # Each feature is (chart, domain, polynomial, original query, action word).
    # Query -1 is the constant-one definedness observation.
    B=[];groups={}
    def add(s,D,q,j,w):
        if D is None:return
        A,b,k=q;n=dims[s];row=tuple(map(int,np.r_[A.ravel(),b,k]%3))
        rows=groups.setdefault((s,D),[])
        if rank(rows+[row],n*n+n+1)>len(rows):
            rows.append(row);B.append((s,D,q,j,w))
    for s,n in enumerate(dims):
        add(s,(),(np.zeros((n,n),dtype=np.int64),np.zeros(n,dtype=np.int64),1),-1,())
        for j,q in enumerate(queries[s]):add(s,(),q,j,())
    i=0
    while i<len(B):
        s,D,q,j,w=B[i];i+=1
        for a,(u,v,M,c,G) in enumerate(actions):
            if v==s:add(u,domain_pull(D,M,c,G),pull(q,M,c),j,(a,)+w)
    return B


def classes(items):
    ids={};return tuple(ids.setdefault(x,len(ids)) for x in items)


def verify(dims,queries,actions):
    B=closure(dims,queries,actions)
    states=[(s,tuple(x)) for s,n in enumerate(dims) for x in product(range(3),repeat=n)]
    ix={x:i for i,x in enumerate(states)};base=[];edges=[];sig=[]
    for s,xx in states:
        x=np.array(xx,dtype=np.int64);base.append((s,tuple(val(q,x) for q in queries[s])))
        edges.append(tuple(ix[(v,tuple((M@x+c)%3))] if s==u and inside(G,x) else -1 for u,v,M,c,G in actions))
        row=[]
        for t,D,q,j,w in B:
            if t!=s:continue
            z=x;cur=s;ok=True
            for a in w:
                u,v,M,c,G=actions[a]
                if cur!=u or not inside(G,z):ok=False;break
                cur=v;z=(M@z+c)%3
            assert ok==inside(D,x)
            actual=(1 if j==-1 else val(queries[cur][j],z)) if ok else 0
            expected=val(q,x) if inside(D,x) else 0
            assert actual==expected;row.append(expected)
        sig.append((s,tuple(row)))
    p=classes(base)
    while True:
        v=classes([(base[i],tuple(-1 if j<0 else p[j] for j in ns)) for i,ns in enumerate(edges)])
        if v==p:break
        p=v
    assert classes(sig)==p
    return len(states),len(B),len(set(p))


def main():
    rng=np.random.default_rng(369);states=features=0
    for _ in range(100):
        dims=(1,2);queries=[];actions=[]
        for n in dims:
            A=rng.integers(0,3,(n,n));queries.append([((A+A.T)%3,rng.integers(0,3,n),int(rng.integers(0,3)))])
        for u,v in [(0,1),(1,0),(1,1)]:
            n,d=dims[u],dims[v];G=rref(rng.integers(0,3,(1,n+1)),n)
            if G is not None:actions.append((u,v,rng.integers(0,3,(d,n)),rng.integers(0,3,d),G))
        s,f,_=verify(dims,queries,actions);states+=s;features+=f
    print('PASS 100 guarded cross-scale systems;',states,'tagged states;',features,'actual masked features')
    # Same present observation x0; hidden residual x1 controls promotion.
    # Target retains source and appends an explicit fresh coordinate 1.
    dims=(2,3);queries=[[(np.zeros((2,2),dtype=np.int64),np.array([1,0]),0)],[(np.zeros((3,3),dtype=np.int64),np.array([1,0,0]),0)]]
    actions=[(0,1,np.array([[1,0],[0,1],[0,0]]),np.array([0,0,1]),((0,1,1),))]
    s,f,c=verify(dims,queries,actions);assert c==9
    B=closure(dims,queries,actions)
    x=np.array([0,0]);y=np.array([0,1]);assert val(queries[0][0],x)==val(queries[0][0],y)
    assert any(t==0 and j==-1 and w==(0,) and inside(D,x)!=inside(D,y) for t,D,q,j,w in B)
    print('PASS promotion admission collision; 9 future classes over 36 states; original residual retained')
    # Source Sign active-phase order from HalfChartNineRingQuotientExact.
    active=(2,3,4,5,6,8,9,10,11,0)
    for shift in (0,4,8):
        ring=tuple((x+shift)%12 for x in active)
        for start in range(10):
            for sign in (-1,1):
                for n in range(101):
                    p=ring[start];trace=[p]
                    for i in range(n):
                        target=ring[(start+sign*(i+1))%10]
                        while p!=target:p=(p+sign)%12;trace.append(p)
                    assert len(trace)-1==12*(n//10)+sum((sign*(ring[(start+sign*(j+1))%10]-ring[(start+sign*j)%10]))%12 for j in range(n%10))
                    assert trace[-1]==ring[(start+sign*n)%10]
    a=[(2+i)%12 for i in range(13)];b=[(2-i)%12 for i in range(13)]
    assert a!=b and a[0]==b[0] and a[-1]==b[-1] and sorted(a)==sorted(b)
    print('PASS 6060 role/start/sign/ordinal macro traces; equal population and endpoints do not determine order')


if __name__=='__main__':main()
