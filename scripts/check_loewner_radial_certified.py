#!/usr/bin/env python3
"""Exact Gaussian-rational radial chart and inverse certificates.
JMD/DASHI; classical Loewner/Koenigs theory and Theodosiadis retain credit.
Analytic majorants are proved in the roadmap, not by this finite checker.
"""
from fractions import Fraction as Q
from dataclasses import dataclass

@dataclass(frozen=True)
class C:
    x: Q = Q(0)
    y: Q = Q(0)
    def __add__(a,b): return C(a.x+b.x,a.y+b.y)
    def __sub__(a,b): return C(a.x-b.x,a.y-b.y)
    def __mul__(a,b): return C(a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x)
    def scale(a,k): return C(a.x*k,a.y*k)
    def conj(a): return C(a.x,-a.y)
    def norm2(a): return a.x*a.x+a.y*a.y
    def upper(a): return abs(a.x)+abs(a.y)
    def __truediv__(a,b): return (a*b.conj()).scale(1/b.norm2())
    def rounded(a,bits):
        n=1<<bits
        return C(Q(round(a.x*n),n),Q(round(a.y*n),n))

ONE=C(Q(1)); ZERO=C()
R=Q(1,8); R0=Q(1,32)

def coefficients(drivers,angular,N):
    assert N>=1 and drivers and len({z for z,b in drivers})==len(drivers)
    assert all(z.norm2()==1 and b>0 for z,b in drivers)
    B=sum(b for z,b in drivers); alpha=C(-B,Q(angular))
    powers=[ONE for _ in drivers]; q=[alpha]; h=[ZERO,ONE]
    for k in range(1,N):
        powers=[p*z.conj() for p,(z,b) in zip(powers,drivers)]
        q.append(sum((p.scale(-2*b) for p,(z,b) in zip(powers,drivers)),ZERO))
    for n in range(2,N+1):
        s=sum(((q[k]*h[n-k]).scale(n-k) for k in range(1,n)),ZERO)
        h.append(s.scale(-1)/alpha.scale(n-1))
        assert alpha.scale(n-1)*h[n]+s==ZERO
    return h

def eval_poly(h,z):
    v=ZERO
    for c in reversed(h): v=v*z+c
    return v

def tail(h,z):
    u=z.upper()/R
    assert u<1
    return Q(5,3)*R*u**len(h)/(1-u)

def inverse(h,w,bits=64,steps=30):
    assert w.upper()<3*R0/4
    z=w.rounded(bits)
    for _ in range(steps):
        assert z.norm2()<=R0**2
        z=(w+z-eval_poly(h,z)).rounded(bits)
    assert z.norm2()<=R0**2
    error=Q(4,3)*((eval_poly(h,z)-w).upper()+tail(h,z))
    return z,error

def main():
    fixtures=[([(ONE,Q(1))],0),
              ([(ONE,Q(1)),(C(Q(-1)),Q(2))],2),
              ([(ONE,Q(1)),(C(Q(3,5),Q(4,5)),Q(2)),(C(Q(0),Q(-1)),Q(3))],-3),
              ([(ONE,Q(1)),(C(Q(-1)),Q(1)),(C(Q(0),Q(1)),Q(1)),(C(Q(0),Q(-1)),Q(1))],1)]
    count=0
    for drivers,a in fixtures:
        h=coefficients(drivers,a,24)
        h2=coefficients(drivers,a,25)
        assert h==h2[:-1]
        for w in [C(Q(1,128)),C(Q(1,256),Q(1,256)),C(Q(-1,128),Q(1,512))]:
            z,e=inverse(h,w)
            z2,e2=inverse(h2,w)
            assert (z-z2).norm2()<=(e+e2)**2
            assert e<Q(1,10**14)
            count+=1
    # Original symmetric m=4 implies no terms outside 1 mod 4.
    assert all(c==ZERO for n,c in enumerate(h) if n%4!=1)
    print('PASS: 4 original radial sources; 96 coefficient recurrence checks;')
    print(f'PASS: {count} certified inverse targets, error < 1e-14; symmetric m=4 support')

if __name__=='__main__': main()
