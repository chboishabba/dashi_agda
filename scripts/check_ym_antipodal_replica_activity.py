#!/usr/bin/env python3
"""Exact finite signed replica algebra; not continuous Wilson integration."""
from itertools import product, combinations
from fractions import Fraction as F
from random import Random
import hashlib


def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)

def adj(a): return (a[0],-a[1],-a[2],-a[3])
def word(xs):
    u=(1,0,0,0)
    for x in xs: u=mul(u,x)
    return u

def chi(s,A):
    p=1
    for i in A: p*=s[i]
    return p

def subsets(n): return [A for k in range(n+1) for A in combinations(range(n),k)]

def run():
    rng=Random(1205); count=0
    # 9 -> 5 antipodal orbits; the fixed centre has no orientation bit.
    grid=list(product((-1,0,1),repeat=2))
    classes={min(x,tuple(-v for v in x)) for x in grid}
    assert len(classes)==5; count+=1
    for x in grid:
        c=min(x,tuple(-v for v in x))
        sign=0 if c==(0,0) else (1 if x==c else -1)
        assert tuple(sign*v for v in c)==x; count+=1
    # Actual four-factor noncommutative fundamental SU(2) plaquette words.
    # Midpoint/difference quaternion coordinates may be nonunit; only the
    # original reconstructed sign endpoints are group elements.
    units=[tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
    signs=list(product((-1,1),repeat=4)); subs=subsets(4)
    for _ in range(128):
        pair=[(rng.choice(units),rng.choice(units)) for i in range(4)]
        def tr(s):
            xs=[pair[i][int(s[i]==1)] for i in range(4)]
            return word(xs[:2]+list(map(adj,xs[2:])))[0]
        def pairlog(s): return tr(s)+tr(tuple(-x for x in s))
        coeff={A:sum(F(pairlog(s)*chi(s,A),16) for s in signs) for A in subs}
        for A in subs:
            if len(A)%2: assert coeff[A]==0; count+=1
            if any(pair[i][0]==pair[i][1] for i in A): assert coeff[A]==0; count+=1
            factors=[]
            for i,(u,v) in enumerate(pair):
                q=tuple(F(b-a,2) if i in A else F(a+b,2) for a,b in zip(u,v))
                factors.append(adj(q) if i>=2 else q)
            assert coeff[A]==(0 if len(A)%2 else 2*word(factors)[0]); count+=1
        for s in signs:
            assert sum(c*chi(s,A) for A,c in coeff.items())==pairlog(s); count+=1
    # Positive activation with frustrated signs; use exp(|J|)=r rational.
    for r in map(F,(1,2,3,5,11)):
        for target,spin in product((-1,1),repeat=2):
            w=r if spin==target else 1/r
            inactive=1/r; active=(r-1/r) if spin==target else F(0)
            assert inactive+active==w; count+=1
            assert active/w==(1-1/r**2 if spin==target else 0); count+=1
    # Exact covariance of retained conditional means, versus full marks.
    states=list(product(range(3),repeat=2)); w=[F(i+1,45) for i in range(9)]
    for _ in range(64):
        f=[F(rng.randrange(-5,6)) for _ in states]; g=[F(rng.randrange(-5,6)) for _ in states]
        mass=[sum(w[i] for i,s in enumerate(states) if s[0]==j) for j in range(3)]
        mf=[sum(w[i]*f[i] for i,s in enumerate(states) if s[0]==j)/mass[j] for j in range(3)]
        mg=[sum(w[i]*g[i] for i,s in enumerate(states) if s[0]==j)/mass[j] for j in range(3)]
        cov=sum(mass[j]*mf[j]*mg[j] for j in range(3))-sum(mass[j]*mf[j] for j in range(3))*sum(mass[j]*mg[j] for j in range(3))
        assert cov==sum(w[i]*w[j]*(mf[x[0]]-mf[y[0]])*(mg[x[0]]-mg[y[0]]) for i,x in enumerate(states) for j,y in enumerate(states))/2; count+=1
        full=sum(w[i]*f[i]*g[i] for i in range(9))-sum(w[i]*f[i] for i in range(9))*sum(w[i]*g[i] for i in range(9))
        assert full==cov+sum(w[i]*(f[i]-mf[x[0]])*(g[i]-mg[x[0]]) for i,x in enumerate(states)); count+=1
    print(f'PASS {count} exact finite assertions; no continuous or physical gap claim')

if __name__=='__main__': run()
