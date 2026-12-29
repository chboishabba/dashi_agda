from itertools import product, combinations
from collections import Counter
from math import comb
import sympy as sp

# Independent arithmetic: no imports from the JavaScript acquisition receiver.
V=((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1))
def image(cols):
    return Counter(tuple(sum(s*v[i] for s,v in zip(y,cols))%3 for i in range(len(cols[0]))) for y in product((1,2), repeat=len(cols)))
C=image(V)
assert set(C)==set(product(range(3), repeat=3)) and sum(C.values())==64
# Every independent basis change and sign scaling preserves coverage.
changes=0
for a in product(range(3),repeat=9):
    # Explicit determinant, avoid repeated symbolic construction.
    x,y,z,u,v,w,p,q,r=a
    if (x*(v*r-w*q)-y*(u*r-w*p)+z*(u*q-v*p))%3==0: continue
    changes+=1
    # Invertible map of all 27 images, not a new exhaustive witness search.
    assert len({((x*i+y*j+z*k)%3,(u*i+v*j+w*k)%3,(p*i+q*j+r*k)%3) for i,j,k in C})==27
for scales in product((1,2),repeat=6):
    assert image(tuple(tuple(s*x%3 for x in v) for s,v in zip(scales,V)))==C
# Every distinct five-direction subset in the projective plane misses a point.
P=[v for v in product(range(3),repeat=3) if next((x for x in v if x),0)==1]
hist=Counter(len(image(cols)) for cols in combinations(P,5))
assert max(hist)<27
# Pascal/zeta equivalence and exact self-inverse over F2.
checks=0
for k in range(1,7):
    n=2**k
    Z=sp.Matrix(n,n,lambda a,b:int(a&b==a))
    assert all(Z[a,b]==comb(b,a)%2 for a in range(n) for b in range(n))
    assert Z.det()==1
    assert all(x%2==0 for x in Z*Z-sp.eye(n))
    assert sum(Z)==3**k
    checks+=n*n
print({'multiplicity_histogram':dict(sorted(Counter(C.values()).items())), 'GL3_basis_changes':changes,'sign_scales':64,'five_direction_sets':sum(hist.values()),'five_direction_coverage':dict(hist),'zeta_entries':checks})
