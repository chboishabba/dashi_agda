#!/usr/bin/env python3
"""Finite affine future closure of quadratic consumers (F3).
Original history coefficient chart must already be acquired. Constants are
removed only for equality observations, never for phase population counts.
"""
from itertools import product
import numpy as np
from check_history_quadratic_phase import rank


def pull(A,b,M,c):
    return M.T@A@M%3, M.T@(b+2*A@c)%3


def closure(queries,actions,n):
    rows=[];basis=[];words=[];cursor=0
    def insert(A,b,origin,word):
        row=np.concatenate((A.ravel(),b))%3
        if rank(np.asarray(rows+[row]).reshape(-1,n*n+n))>len(rows):
            rows.append(row);basis.append((A,b));words.append((origin,word))
    for j,(A,b) in enumerate(queries):insert(A,b,j,())
    while cursor<len(basis):
        A,b=basis[cursor];j,w=words[cursor];cursor+=1
        for i,(M,c) in enumerate(actions):insert(*pull(A,b,M,c),j,(i,)+w)
    return basis,words


def value(q,x):
    A,b=q;return int((x@A@x+b@x)%3)


def signature(qs,x):return tuple(value(q,x) for q in qs)


def classes(signatures):
    ids={};return tuple(ids.setdefault(s,len(ids)) for s in signatures)


def oracle(queries,actions,points):
    idx={tuple(x):i for i,x in enumerate(points)}
    nexts=[[idx[tuple((M@x+c)%3)] for M,c in actions] for x in points]
    base=[signature(queries,x) for x in points];p=classes(base)
    while True:
        q=classes([(base[i],tuple(p[j] for j in ns)) for i,ns in enumerate(nexts)])
        if q==p:return p
        p=q


def observer_rank(basis,n):
    return rank(np.vstack([v for A,b in basis for v in (A,b.reshape(1,n))])) if basis else 0


def verify(queries,actions,n):
    B,W=closure(queries,actions,n)
    assert len(B)<=n*(n+3)//2
    pts=[np.array(x,dtype=np.int64) for x in product(range(3),repeat=n)]
    assert classes([signature(B,x) for x in pts])==oracle(queries,actions,pts)
    for (A,b),(j,w) in zip(B,W):
        def f(x):
            for i in w:
                M,c=actions[i];x=(M@x+c)%3
            return value(queries[j],x)
        offset=f(np.zeros(n,dtype=np.int64))
        assert all(value((A,b),x)==(f(x)-offset)%3 for x in pts)
    actual=[v for v in pts if all(signature(B,x)==signature(B,(x+v)%3) for x in pts)]
    assert len(actual)==3**(n-observer_rank(B,n))
    return len(B),observer_rank(B,n),len(pts)


def main():
    rng=np.random.default_rng(369);cases=points=0
    for n in range(1,4):
        for _ in range(40):
            qs=[]
            for _ in range(int(rng.integers(1,4))):
                A=rng.integers(0,3,(n,n));qs.append(((A+A.T)%3,rng.integers(0,3,n)))
            acts=[(rng.integers(0,3,(n,n)),rng.integers(0,3,n)) for _ in range(2)]
            _,_,p=verify(qs,acts,n);cases+=1;points+=p
    print('PASS',cases,'affine future systems;',points,'states; exact stable partitions, actual query words and translation kernels')
    # Original H45 passive rechart. Also inspect it as a separately
    # declared active map, not an assertion of historical dynamics.
    L=np.array([[-1,1,0],[-1,0,1],[1,0,0]])%3;c=np.array([1,2,2]);pts=np.array(list(product(range(3),repeat=3)))
    H=rng.integers(0,20,len(pts));target=(pts@L.T+c)%3
    for k in pts:
        lhs=np.bincount(target@k%3,weights=H,minlength=3).astype(int)
        rhs=np.bincount((pts@(L.T@k)+k@c)%3,weights=H,minlength=3).astype(int)
        assert np.array_equal(lhs,rhs)
    for x in pts:
        for y in pts:assert np.array_equal((L@x+c-L@y-c)%3,L@(x-y)%3)
    q=(np.zeros((3,3),dtype=np.int64),np.array([1,0,0]));r,o,_=verify([q],[(L,c)],3);assert (r,o)==(3,3)
    changed=sum(np.count_nonzero(x)!=np.count_nonzero(L@x%3) for x in pts)
    print('PASS H45: 27 dual directions, 729 residual pairs; support-weight changes',changed,'; active future rank',r)
    # Actual nuclear operator N and trigram exchange S. N has rank four;
    # both N and N S reconstruct all six input coordinates.
    N=lambda x:tuple(x[i] for i in (1,2,3,2,3,4))
    S=lambda x:x[3:]+x[:3]
    reopen=lambda u,v:(v[2],u[0],u[1],u[2],u[5],v[1])
    for alphabet in (range(3),(-1,1),(6,7,8,9)):
        xs=list(product(alphabet,repeat=6));p={N(x) for x in xs};f={(N(x),N(S(x))) for x in xs}
        assert len(p)==len(alphabet)**4 and len(f)==len(xs)
        assert all(reopen(N(x),N(S(x)))==x for x in xs)
        print('PASS nuclear/exchange alphabet',len(alphabet),'present classes',len(p),'future classes',len(f),'source lifts per present class',len(alphabet)**2)
    # On the original cast, primary-only observations cannot recover
    # moving masks even after every coordinate permutation/sign reversal.
    prim=lambda x:tuple(1 if v in (7,9) else -1 for v in x)
    casts=list(product((6,7,8,9),repeat=6));h={}
    for x in casts:
        key=(N(prim(x)),N(S(prim(x))));h[key]=h.get(key,0)+1
    assert len(h)==64 and set(h.values())=={64}
    print('PASS primary-only future observation retains 64 moving masks per primary hexagram')


if __name__=='__main__':main()
