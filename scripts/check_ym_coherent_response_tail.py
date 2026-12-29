"""Exact finite controls for P.53; no interacting continuum integration."""
from fractions import Fraction as F
from itertools import product
import sympy as S


def run():
    checks = 0
    def check(ok):
        nonlocal checks
        assert ok
        checks += 1
    for L, d, t0 in product(range(9, 37), range(1, 6), range(1, 5)):
        if 2*t0+d >= L:
            continue
        qs = (F(1, 5), F(1, 2), F(9, 10), F(99, 100), F(1))
        weights = (F(2), F(1, 3), F(1, 7), F(1, 11), F(5))
        def K(t):
            return sum(A*(q**t+q**(L-t)) for A,q in zip(weights,qs))
        total = F(0)
        prev = None
        for n in range(L):
            t = t0+n*d
            if 2*t+d >= L:
                break
            J = K(t)-K(t+d)
            check(J >= 0)
            if prev is not None:
                check(J <= prev)
            prev = J
            total += J
            check(total == K(t0)-K(t+d))
            check((n+1)*J <= K(t0))
            if n:
                sharp = F(n**n, (n+1)**(n+1))
                check(J <= sharp*K(t0))
    for n in range(1, 81):
        x = F(n,n+1)
        sharp = F(n**n,(n+1)**(n+1))
        check(x**n*(1-x) == sharp)
        for j in range(101):
            xj = F(j,100)
            check(xj**n*(1-xj) <= sharp)
    # Loewner inequality on signed/complex word combinations. Every pair
    # contributes a nonnegative rank-one outer product, including mixed words.
    # This uses exact rational real and imaginary components.
    import random
    rng = random.Random(53)
    for L, d, t0 in ((17, 3, 2), (29, 4, 3), (41, 5, 2)):
        qs = (F(1, 5), F(1, 2), F(9, 10), F(1))
        z = [[(F(rng.randint(-4, 4)), F(rng.randint(-4, 4)))
              for _ in range(4)] for q in qs]
        for n in range(1, L):
            t = t0+n*d
            if 2*t+d >= L:
                break
            base = [q**t0+q**(L-t0) for q in qs]
            delta = [q**t*(1-q**d)*(1-q**(L-2*t-d)) for q in qs]
            sharp = F(n**n,(n+1)**(n+1))
            check(all(0 <= v <= sharp*b for v,b in zip(delta,base)))
            for _ in range(20):
                w = [(F(rng.randint(-3,3)), F(rng.randint(-3,3))) for _ in range(4)]
                norm = []
                for row in z:
                    re = sum(a*c-b*d for (a,b),(c,d) in zip(row,w))
                    im = sum(a*d+b*c for (a,b),(c,d) in zip(row,w))
                    norm.append(re*re+im*im)
                check(0 <= sum(v*a for v,a in zip(delta,norm)) <= sharp*sum(b*a for b,a in zip(base,norm)))
            # Mixed response Cauchy-Schwarz with complex coordinates.
            for i,j in product(range(4),repeat=2):
                re = sum(v*(row[i][0]*row[j][0]+row[i][1]*row[j][1]) for v,row in zip(delta,z))
                im = sum(v*(row[i][1]*row[j][0]-row[i][0]*row[j][1]) for v,row in zip(delta,z))
                di = sum(v*(row[i][0]**2+row[i][1]**2) for v,row in zip(delta,z))
                dj = sum(v*(row[j][0]**2+row[j][1]**2) for v,row in zip(delta,z))
                check(re*re+im*im <= di*dj)
    # A static atom plus a gapless positive continuum of energies.  For
    # density E^7 exp(-E), the Laplace transform is 7!/(1+T)^8.
    E,T,s = S.symbols('E T s', positive=True)
    check(S.integrate(E**7*S.exp(-(1+T)*E),(E,0,S.oo)) == 5040/(T+1)**8)
    J = 5040*((T+1)**-8-(T+s+1)**-8)
    check(S.limit(T**9*J,T,S.oo) == 40320*s)
    # Free curvature spectral density ~ E^3; quadratic convolution ~ E^7.
    u = S.symbols('u', nonnegative=True)
    check(S.integrate(u**3*(E-u)**3,(u,0,E)) == E**7/140)
    # Near-static finite atom can saturate the universal bound at any given n.
    for n in range(1,81):
        q = F(n,n+1)
        check(q**n*(1-q) == F(n**n,(n+1)**(n+1)))
    print(f'{checks} exact assertions PASS')


if __name__ == '__main__':
    run()
