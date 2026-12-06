#!/usr/bin/env python3
"""Exact nonabelian native collar inequalities, no continuum or kernel claim."""
from itertools import product, permutations
from random import Random
from fractions import Fraction as Q
G=tuple(permutations(range(3))); I=(0,1,2)
def mul(a,b):return tuple(a[b[i]] for i in range(3))
def inv(a):return tuple(a.index(i) for i in range(3))
def deficit(a):return 3-sum(i==a[i] for i in range(3))
def check(M,seed):
    rng=Random(seed); L=2*M; ax=range(4)
    roots=list(product(range(M),repeat=4)); sites=list(product(range(L),repeat=4))
    def step(x,i):return tuple((a+(k==i))%L for k,a in enumerate(x))
    def root(x):return tuple(a//2 for a in x)
    def tree(x,i):return x[i]%2==0 and all(x[j]%2==0 for j in range(i+1,4))
    def selected(x,i):return x[i]%2==1 and all(x[j]%2==0 for j in ax if j!=i)
    E=[(x,i) for x in sites for i in ax]
    F={e for e in E if not (tree(*e) or selected(*e))}
    W={(r,i):rng.choice(G) for r in roots for i in ax}
    J={(x,i):W[root(x),i] if x[i]%2 else I for x,i in E}
    V={e:rng.choice(G) if e in F else I for e in E}
    U={e:mul(V[e],J[e]) for e in E}
    faces=[(root(x),((x,i),(step(x,i),j),(step(x,j),i),(x,j))) for x in sites for i in ax for j in ax if i<j]
    def energy(A,edges):
        a,b,c,d=map(A.__getitem__,edges)
        return deficit(mul(mul(mul(a,b),inv(c)),inv(d)))
    d={e:deficit(V[e]) for e in F}
    dJ=[energy(J,es) for _,es in faces]
    eta=max(dJ)
    D=[energy(U,es) for _,es in faces]; checks=0
    for k,(_,es) in enumerate(faces):
        assert D[k]<=5*(sum(d.get(e,0) for e in es)+dJ[k]);checks+=1
    origin=rng.choice(roots)
    def dist(r):return max(min((a-b)%M,(b-a)%M) for a,b in zip(r,origin))
    for radius in range(M//2+1):
        B={r for r in roots if dist(r)<=radius}
        inside={e for e in F if root(e[0]) in B}
        shell={e for e in F if dist(root(e[0]))==radius+1}
        db=sum(d[e] for e in inside);ds=sum(d[e] for e in shell)
        anchored=[k for k,(r,_) in enumerate(faces) if r in B]
        affected=[k for k,(_,es) in enumerate(faces) if any(e in inside for e in es)]
        assert db<=48*sum(D[k] for k in anchored);checks+=1
        assert len(affected)<=270*len(B);checks+=1
        assert all(all(e not in F or e in inside or e in shell for e in faces[k][1]) for k in affected);checks+=1
        sa=sum(D[k] for k in affected)
        assert Q(db,48)-30*ds-480*eta*len(B)<=sa;checks+=1
        assert sa<=30*(db+ds)+1350*eta*len(B);checks+=1
        reset={e:J[e] if e in inside else U[e] for e in E}
        assert sum(energy(reset,faces[k][1]) for k in affected)<=30*ds+1350*eta*len(B);checks+=1
        assert len(B)<=(2*radius+1)**4;checks+=1
    return checks

def growth():
    # The first small-shell radius exists because finite support ends.
    rng=Random(24); checks=0; delta=Q(1,5760)
    for _ in range(1024):
        shells=[Q(rng.randrange(1,100),rng.randrange(1,10)) for _ in range(8)]+[Q(0)]
        d=shells[0]
        for r in range(len(shells)-1):
            assert d>=(1+delta)**r*shells[0];checks+=1
            if shells[r+1]<=delta*d:break
            d+=shells[r+1]
        else:raise AssertionError('no collar')
        assert shells[r+1]<=delta*d;checks+=1
    assert Q(1,48)-60*delta==Q(1,96)
    return checks+1
if __name__=='__main__':
    n=sum(check(m,s) for m in (2,3,4) for s in range(4))
    g=growth();print('PASS',n,'nonabelian collar checks;',g,'adaptive growth checks')
