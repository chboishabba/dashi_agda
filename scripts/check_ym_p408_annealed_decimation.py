"""Finite geometry and algebra checks for annealed raw-link decimation.
No test asserts a Wilson moment admission or continuum spectral gap.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict
import sympy as sp

count = 0

def check(x):
    global count
    assert x
    count += 1

for L in [(4,4,4,4),(6,4,6,4),(6,6,6,6)]:
    sites = list(product(*(range(l) for l in L)))
    def step(x,i):
        return tuple((v+1)%L[j] if j==i else v for j,v in enumerate(x))
    for mu in range(4):
        def selected(e):
            x,i=e
            return i==mu and sum(x[j] for j in range(4) if j!=mu)%2==0
        incidence=defaultdict(set)
        faces=defaultdict(set)
        for x in sites:
            for i,j in combinations(range(4),2):
                edges=[(x,i),(step(x,i),j),(step(x,j),i),(x,j)]
                pivots=[e for e in edges if selected(e)]
                check(len(pivots)==int(mu in (i,j)))
                if pivots:
                    e=pivots[0]
                    faces[e].add((x,i,j))
                    for f in edges:
                        if f!=e:
                            incidence[f].add(e)
        check(len(faces)==len(sites)//2)
        check(sum(map(len,faces.values()))==len(set().union(*faces.values())))
        neighbors=defaultdict(set)
        for e in faces:
            check(len(faces[e])==6)
        for f,A in incidence.items():
            check(len(A)<=6)
            for e in A:
                neighbors[e].update(A-{e})
        for e in faces:
            check(len(neighbors[e])<=90)
            check(all(e in neighbors[f] for f in neighbors[e]))

# Smooth radial extension of |S| at radius R; value, gradient, Hessian.
r,R=sp.symbols('r R',positive=True)
rho=R+(r*r-R*R)/(2*R)-(r*r-R*R)**2/(8*R**3)
check(sp.expand(8*R**3*(rho-r)+(r-R)**3*(r+3*R))==0)
for j in range(3):
    check(sp.simplify(sp.diff(rho-r,r,j).subs(r,R))==0)

# Exact six-staple energy bound in rational unit-quaternion fixtures.
V=[(Q(1),Q(0)),(Q(-1),Q(0)),(Q(3,5),Q(4,5)),(Q(3,5),Q(-4,5))]
for row in product(V,repeat=6):
    S=tuple(sum(v[i] for v in row) for i in range(2))
    r2=sum(x*x for x in S)
    check(0<=r2<=36)
    for u in V:
        dot=sum(x*y for x,y in zip(u,S))
        check(dot*dot<=r2)
        check(6-dot>=0)
    # Cancellation and all-aligned cases included; exact squared deficit identity.
    pair=sum(1-sum(x*y for x,y in zip(a,b)) for a,b in combinations(row,2))
    check(36-r2==2*pair)
print(f'{count} exact assertions PASS')
