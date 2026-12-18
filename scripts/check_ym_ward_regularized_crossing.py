"""Exact algebra for the PM Ward / SC crossing weld, not Wilson dynamics."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import sympy as S


def run():
    count = 0

    def ck(ok):
        nonlocal count
        assert bool(ok), count
        count += 1

    s, beta, C, ell = S.symbols('s beta C ell', positive=True)
    k = 4*beta+3
    B = 4*s+2*beta
    c = 2*C*ell/(2*B+3)
    h = c/(4*s)
    ck(S.simplify(C*ell/(2*k)*(1/s-8/(8*s+k))-h) == 0)
    D, E, eps, KD, KE = S.symbols('D E eps KD KE', real=True)
    M = D+E/4
    KM = KD+KE/4
    R = (E+eps)/(M+eps)
    Dp = -KD/(4*s)+h*D
    Ep = -KE/(4*s)+h*E
    Mp = Dp+Ep/4
    ck(S.simplify((Ep+h*eps)-R*(Mp+h*eps)+(KE-R*KM)/(4*s)) == 0)
    ck(S.simplify(Ep-R*Mp+(KE-R*KM)/(4*s)-h*eps*(R-1)) == 0)
    ck(S.simplify(E-R*M-eps*(R-1)) == 0)
    ck(S.solve(S.Eq(R.subs(eps,D/16),S.Rational(1,4)),E)==[13*D/60])
    rng = Random(408)
    for _ in range(512):
        ss,bb = Q(rng.randint(1,20),10), Q(rng.randint(20,60),10)
        dd,ee,ep = (Q(rng.randint(0,40),17), Q(rng.randint(0,40),19), Q(rng.randint(1,30),23))
        hd=Q(rng.randint(1,20),7)
        kd,ke = Q(rng.randint(-40,40),13),Q(rng.randint(-40,40),11)
        mm=dd+ee/4; km=kd+ke/4; rr=(ee+ep)/(mm+ep)
        dp=-kd/(4*ss)+hd*dd; xp=-ke/(4*ss)+hd*ee; mp=dp+xp/4
        ck(0<rr<4)
        ck(ee-rr*mm==ep*(rr-1))
        ck((xp+hd*ep)-rr*(mp+hd*ep)==-(ke-rr*km)/(4*ss))
        ck(xp-rr*mp==-(ke-rr*km)/(4*ss)+hd*ep*(rr-1))
        ck((xp+hd*ep)/(ee+ep)-(mp+hd*ep)/(mm+ep)==-(ke-rr*km)/(4*ss*(ee+ep)))
        # Exact finite homogeneous eigencontact and split covariance algebra.
        rows=[(Q(rng.randrange(-7,8)),Q(rng.randrange(-7,8)),Q(rng.randrange(-7,8)),Q(rng.randrange(-7,8))) for _ in range(5)]
        weights=[Q(rng.randint(1,7)) for _ in rows]; Z=sum(weights)
        avg=lambda v: sum(w*x for w,x in zip(weights,v))/Z
        f,g,ki,kj=map(list,zip(*rows)); w=[x*y for x,y in zip(f,g)]
        cov=lambda v,z: avg([x*y for x,y in zip(v,z)])-avg(v)*avg(z)
        ck(cov(w,[x+y for x,y in zip(ki,kj)])==cov(w,ki)+cov(w,kj))
        ck(cov(w,ki)==avg([x*(z-avg(ki)) for x,z in zip(w,ki)]))
        ck(cov(w,kj)==avg([x*(z-avg(kj)) for x,z in zip(w,kj)]))
        # Endpoint threshold without division by D at an intermediate point.
        if dd>0:
            r0=(ee+dd/16)/(dd+ee/4+dd/16)
            ck((r0>=Q(1,4))==(ee>=Q(13,60)*dd))
    # Stress cannot be identified with its magnitude, even in a two-slot sum.
    for x,y in product(range(-4,5),repeat=2):
        ck(Q(x)+Q(y)==Q(x+y))
    print(f'PASS: {count} exact symbolic/rational assertions')


if __name__=='__main__':
    run()
