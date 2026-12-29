"""Finite regression for the RA224/CP093 primitive precision ladder.

Source: Jose Brox programme, RA223-224 and CP093-P2 (2026-12-14).
These are cohomology-presentation controls, NOT a syntomic computation.
"""
from itertools import product
from math import gcd


def ladder():
    groups = cases = exclusions = lost = 0
    for p in (2, 3, 5):
        for a, b in product((p, p**2, p**3, p**4), repeat=2):
            for r in range(b):
                if a*r % b:
                    continue
                I = {r*x % b for x in range(a)}
                groups += 1
                for k, h, L in product((p, p*p), repeat=3):
                    c, G = k*L, k*h
                    C = {x for x in range(b) if c*x % b == 0}
                    cI = {c*x % b for x in I}
                    J = set(range(0,b,gcd(gcd(r,b),b//gcd(c,b))))
                    assert all(u in J for u in I) and all(u in J for u in C)
                    m = gcd(h,b)
                    finite = {x % m for x in J}
                    # ker(red_h) is hH, so one can enumerate possible
                    # primitive target reductions without choosing z.
                    for t in range(b):
                        if k*t % b not in I:
                            continue
                        exact = c*t % b in cI
                        assert exact == (t in J)
                        # Independence under arbitrary k-torsion correction.
                        u = b//gcd(k,b)
                        assert exact == ((t+u) % b in J)
                        excluded = t % m not in finite
                        assert not (excluded and exact)
                        cases += 1
                        exclusions += excluded
                        lost += not exact and not excluded
                    # Finite-coefficient Bockstein on [Z --b--> Z],
                    # degrees 0,1. Compare with the reduction of H[c].
                    beta = {((b*x)//c) % m for x in range(c) if b*x % c == 0}
                    assert beta == {x % m for x in C}
    assert exclusions and lost
    return groups, cases, exclusions, lost


def controls():
    for p in (2,3,5,7):
        # A=H=Z/p^4, rho=p^2, k=h=L2=p.
        # rho(Pi)=k*t, t=p, Lambda_h=0, z=1.
        b, k, h, L, t = p**4, p, p, p, p
        I = set(range(0,b,p*p))
        C = {x for x in range(b) if (k*L*x)%b == 0}
        J = {(i+u)%b for i in I for u in C}
        assert t not in J and t%h in {x%h for x in J}
        # Source H^1=0 for [Z --p--> Z] in degrees 1,2,
        # target H^1=Z/p for the same differential in degrees 0,1.
        # The degree-one identity is a chain map. Mod p its image
        # is all H^1, despite the zero integral-source image.
        integral_source_cycles = [x for x in range(-p,p+1) if p*x == 0]
        finite_source_cycles = [x for x in range(p) if p*x % p == 0]
        assert integral_source_cycles == [0]
        assert finite_source_cycles == list(range(p))
    # Pure root norm: |Z|^M=5^v*|a|, and the p-valuation of
    # every Z+Z^h u remains v/M. Check the integral exponent inequality.
    roots=0
    for n in range(3,8):
        M=5**n
        for N1 in range(2,n):
            h=5**(n-N1)
            for v in (1,2,5):
                if h*v<=M//5:
                    assert 0<v<h*v<=M//5
                    assert (h*v-v)>0
                    roots+=1
    return roots


if __name__ == '__main__':
    g,n,e,l=ladder()
    roots=controls()
    print(f'PASS {g} finite maps; {n} marked cases; {e} finite exclusions; {l} unresolved by reduced test; 8 negative controls; {roots} root-depth controls')
