"""Exact cyclotomic retained-packet controls. No analytic zeta claims."""
from itertools import product
from collections import Counter

ROOT = ((1, 0), (0, 1), (-1, -1))
ZERO = (0, 0)
ONE = (1, 0)

def add(x, y):
    return x[0]+y[0], x[1]+y[1]

def mul(x, y):
    a,b=x; c,d=y
    return a*c-b*d, a*d+b*c-b*d

def total(values):
    out=ZERO
    for v in values: out=add(out,v)
    return out

def conj(x): return x[0]-x[1], -x[1]
def scale(k,x): return k*x[0], k*x[1]

def image(S,f): return frozenset(f(x) for x in S)
def subsets(xs):
    return [frozenset(x for i,x in enumerate(xs) if mask>>i&1)
            for mask in range(1<<len(xs))]

# 3 denotes literal scalar zero, distinct from exponent-zero = unity.
X=tuple(range(4)); SS=subsets(X)
reflect=lambda x: (-x)%3 if x!=3 else 3
advance=lambda x: (x+1)%3 if x!=3 else 3
ref=[S for S in SS if image(S,reflect)==S]
cyc=[S for S in SS if image(S,advance)==S]
assert len(ref)==8 and len(cyc)==4
assert set(cyc)=={frozenset(),frozenset({3}),frozenset({0,1,2}),frozenset(X)}
assert frozenset({1,2}) in ref and frozenset({1,2}) not in cyc
assert image({1,2},advance)|{1,2}=={0,1,2}
assert add(ROOT[1],ROOT[2])==(-1,0) and mul(ROOT[1],ROOT[2])==ONE
assert total(ROOT)==ZERO and mul(mul(*ROOT[:2]),ROOT[2])==ONE

# DC mass, scalar-zero count and complex first harmonic reconstruct counts.
# n = number of nonzero phases (not total count including literal zeros).
seen={}
for m in product(range(9),repeat=4):
    m0,m1,m2,z=m; n=m0+m1+m2
    a,b=total(scale(k,r) for k,r in zip(m[:3],ROOT))
    assert (n-a-b)%3==0
    r2=(n-a-b)//3
    assert (a+r2,b+r2,r2,z)==m
    signature=(n,z,a,b)
    assert signature not in seen or seen[signature]==m
    seen[signature]=m
    assert conj((a,b))==total(scale(k,r) for k,r in zip((m0,m2,m1),ROOT))
    assert mul(ROOT[1],(a,b))==total(scale(k,r) for k,r in zip((m2,m0,m1),ROOT))
print('PASS tagged supports:',len(SS),'multiplicity vectors:',len(seen))

# Character transform of the actual C3^d coordinate model.
def dot(k,x): return sum(a*b for a,b in zip(k,x))%3

def ft(R,X):
    return tuple(total(ROOT[dot(k,x)] for x in R) for k in X)

def inverse_scaled(F,X,x):
    return total(mul(v,ROOT[-dot(k,x)%3]) for k,v in zip(X,F))

X2=list(product(range(3),repeat=2)); signatures=set()
for R in subsets(X2):
    F=ft(R,X2); signatures.add(F)
    for x in X2:
        assert inverse_scaled(F,X2,x)==(9*int(x in R),0)
assert len(signatures)==512
D=[frozenset((x,(x+r)%3) for x in range(3)) for r in range(3)]
for r,R in enumerate(D):
    assert image(R,lambda x:((x[0]+1)%3,(x[1]+1)%3))==R
    F=ft(R,X2)
    for k,v in zip(X2,F):
        assert v==(scale(3,ROOT[k[1]*r%3]) if sum(k)%3==0 else ZERO)
assert all([Counter(x[i] for x in R) for i in range(2)]==[Counter(range(3))]*2 for R in D)
assert image(D[1],lambda x:tuple(-a%3 for a in x))==D[2]
assert len({ft(R,X2) for R in D})==3

# A three-leg relation with identical ALL pair marginals but distinct face.
X3=list(product(range(3),repeat=3)); H=[x for x in X3 if sum(x)%3==0]
C=[frozenset(x for x in X3 if sum(x)%3==r) for r in range(3)]
for r,R in enumerate(C):
    for i,j in ((0,1),(0,2),(1,2)):
        assert Counter((x[i],x[j]) for x in R)==Counter(X2)
    for h in H:
        assert image(R,lambda x:tuple((a+b)%3 for a,b in zip(x,h)))==R
    F=ft(R,X3)
    for k,v in zip(X3,F):
        assert v==(scale(9,ROOT[k[0]*r%3]) if k[0]==k[1]==k[2] else ZERO)
    for x in X3: assert inverse_scaled(F,X3,x)==(27*int(x in R),0)
assert len({ft(R,X3) for R in C})==3
# Exhaust all subsets invariant under the kernel-of-sum translations:
# it suffices to enumerate the 8 possible unions of its 3 orbits.
for J in subsets(tuple(range(3))):
    R=frozenset(x for x in X3 if sum(x)%3 in J)
    for h in H: assert image(R,lambda x:tuple((a+b)%3 for a,b in zip(x,h)))==R
print('PASS 512 two-coordinate relations, 4608 exact inverse coordinates')
print('PASS 3 diagonal and 3 face cosets, all pair marginals, mixed spectra, 8 orbit unions')
