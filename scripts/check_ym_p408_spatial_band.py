"""Exact spatial plaquette-band incidence and second-order spectral algebra.
No continuous Wilson spectral estimate or physical-limit proof is tested here.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import sympy as sp

count = 0

def check(condition):
    global count
    assert condition
    count += 1

# Full periodic spatial lattice, no short winding cycles.
for L in (5, 6):
    sites = list(product(range(L), repeat=3))
    def step(x, i):
        return tuple((v+1) % L if j == i else v for j, v in enumerate(x))
    link = {(x, i): 3*k+i for k, x in enumerate(sites) for i in range(3)}
    faces = []
    for x in sites:
        for i, j in combinations(range(3), 2):
            faces.append(frozenset(link[e] for e in [(x,i),(step(x,i),j),(step(x,j),i),(x,j)]))
    n = len(faces)
    bits = [sum(1 << e for e in p) for p in faces]
    facebits = set(bits)
    check(len(facebits) == n)
    inc = defaultdict(set)
    for i, p in enumerate(faces):
        for e in p:
            inc[e].add(i)
    adj = [set().union(*(inc[e] for e in p))-{i} for i,p in enumerate(faces)]
    for i, p in enumerate(faces):
        check(len(adj[i]) == 12)
        check(all(len(p & faces[j]) == 1 for j in adj[i]))
    pairs = set()
    for i, j in combinations(range(n),2):
        k = bits[i] ^ bits[j]
        check(k not in facebits)  # no three-face parity cancellation
        check(k not in pairs)     # no four distinct faces with zero boundary
        pairs.add(k)
    # Independently sum intermediate representation channels using exact
    # squared amplitudes: vacuum/adjoint for identical p; spin 0/2 on
    # shared link, or 8 fundamental links for disjoint plaquettes.
    for r, b in [(F(3,4),F(1,2)), (F(9,10),F(4,5))]:
        lam = r**4
        def R(mu): return (lam+mu)/(lam-mu)
        rv = -R(F(1)); kr = (R(r**6)+3*R(r**6*b))/4
        diag = (R(b**4)-2*rv+12*(kr-rv))/4
        off = (kr-rv)/4
        # Each intermediate channel has a set of plaquette columns that
        # excite it, with equal positive amplitude in those columns.
        acc = defaultdict(F)
        for i in range(n):
            acc[i,i] += R(b**4)/4-n*rv/4
        for i in range(n):
            for j in range(i,n):
                acc[i,j] += R(F(1))/4
        for i,j in combinations(range(n),2):
            coeff = (R(r**6)+3*R(r**6*b))/16 if j in adj[i] else R(lam**2)/4
            acc[i,i] += coeff; acc[j,j] += coeff; acc[i,j] += coeff
        for i in range(n):
            check(acc[i,i] == diag)
            for j in range(i+1,n):
                check(acc[i,j] == (off if j in adj[i] else 0))
            check(sum(acc[min(i,j),max(i,j)] for j in range(n)) == diag+12*off)

# Large temporal coupling expansion from the first Bessel asymptotic.
z = sp.symbols('z', positive=True)
r=1-sp.Rational(3,2)*z; b=1-4*z; lam=r**4
R=lambda mu:(lam+mu)/(lam-mu)
rv=-R(1); kr=(R(r**6)+3*R(r**6*b))/4
for v, answer in [(rv,sp.Rational(1,3)),(kr,sp.Rational(8,21)),(R(b**4),sp.Rational(1,5)),((kr-rv)/4,sp.Rational(1,84)),((R(b**4)-2*rv+12*(kr-rv))/4,sp.Rational(11,420)),((R(b**4)-2*rv+24*(kr-rv))/4,sp.Rational(71,420))]:
    check(sp.limit(z*v,z,0)==answer)
# Second derivative coefficient in degenerate perturbation theory.
l,m=sp.symbols('l m'); check(sp.cancel((l+m)/2+(l+m)**2/(2*(l-m))-l*(l+m)/(l-m))==0)
print(f'{count} exact assertions PASS')
