"""Finite rational controls for the actual-source identities, not Wilson integration."""
from fractions import Fraction as Q
from random import Random
import sympy as s


def conditional(weights, values, labels):
    totals, masses = {}, {}
    for w, x, label in zip(weights, values, labels):
        totals[label] = totals.get(label, Q(0)) + w*x
        masses[label] = masses.get(label, Q(0)) + w
    return [totals[label]/masses[label] for label in labels]


def expectation(weights, values):
    return sum((w*x for w, x in zip(weights, values)), Q(0))


def product(a, b):
    return [x*y for x, y in zip(a,b)]


def run():
    rng = Random(20261205)
    checks = 0
    t, z = s.symbols('t z')
    for trial in range(60):
        n = 16
        weights = [Q(rng.randrange(1,9)) for _ in range(n)]
        mu = [w/sum(weights) for w in weights]
        tilt = [Q(rng.randrange(1,9), 4) for _ in range(n)]
        norm = expectation(mu, tilt)
        w = [a/norm for a in tilt]
        nu = product(mu, w)
        x = [Q(rng.randrange(-5,6),3) for _ in range(n)]
        y = [Q(rng.randrange(-5,6),5) for _ in range(n)]
        labels = [[i//(2**(4-j)) for i in range(n)] for j in range(5)]
        # Actual normalized-density projection budget in reverse RG order.
        density = [conditional(mu,w,lab) for lab in labels]
        previous = [Q(1)]*n
        total = Q(0)
        for d in density:
            total += expectation(mu,[(a-b)**2 for a,b in zip(d,previous)])
            previous=d
        assert total == expectation(mu,[(a-1)**2 for a in w]); checks+=1
        # At each fibre, independent formal expansion of the log of a
        # two-source conditional exponential through bidegree (1,1).
        for lab in labels:
            a=conditional(nu,x,lab); b=conditional(nu,y,lab)
            ab=conditional(nu,product(x,y),lab)
            for i in sorted({lab.index(k) for k in lab}):
                to_s=lambda q:s.Rational(q.numerator,q.denominator)
                # Z(t,z)=1-t E X-z E Y+tz E(XY), modulo t²,z².
                u=-t*to_s(a[i])-z*to_s(b[i])+t*z*to_s(ab[i])
                neg_log=s.Poly(s.expand(-u+u*u/2),t,z)
                assert neg_log.coeff_monomial(t)==to_s(a[i]); checks+=1
                assert neg_log.coeff_monomial(z)==to_s(b[i]); checks+=1
                assert neg_log.coeff_monomial(t*z)==to_s(a[i]*b[i]-ab[i]); checks+=1
            # Difference of conditional variance and total variance is exact.
            xx=conditional(nu,product(x,x),lab)
            assert expectation(nu,[v-m*m for v,m in zip(xx,a)]) + expectation(nu,product(a,a))-expectation(nu,x)**2 == expectation(nu,product(x,x))-expectation(nu,x)**2
            checks+=1
    # First-contact shooting with positive but strongly nonmonotone
    # decrements. On each half-unit cell the endpoint map is affine.
    u0=Q(10)
    def triangle(b):
        f=b-int(b)
        return 2*f if f<=Q(1,2) else 2*(1-f)
    for J in range(1,33):
        def path(b):
            d=1+2*triangle(b)
            return [b-j*d for j in range(J+1)]
        knots=[u0+Q(i,2) for i in range(6*J+1)]
        candidates=[]
        for a,b in zip(knots,knots[1:]):
            fa=path(a)[-1]-u0; fb=path(b)[-1]-u0
            if fa>=0: candidates.append(a)
            if fa<0<=fb: candidates.append(a+(b-a)*(-fa)/(fb-fa))
        if path(knots[-1])[-1]>=u0:candidates.append(knots[-1])
        b=min(candidates)
        p=path(b)
        assert p[-1]==u0; checks+=1
        assert u0+J<=b<=u0+3*J; checks+=1
        assert all(v>=u0+(J-j) for j,v in enumerate(p)); checks+=1
        assert path(u0+Q(1,2))[-1]<path(u0)[-1]; checks+=1
    print(f'{checks} exact rational assertions PASS')

if __name__=='__main__':
    run()
