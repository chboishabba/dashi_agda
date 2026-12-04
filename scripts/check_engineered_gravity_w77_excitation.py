#!/usr/bin/env python3
"""W77 conditional excitation discriminators, not a physical device.
Classical Maxwell mode identity and W76 static reverse thresholds.
"""
from fractions import Fraction as Q
import math
import sympy as s


def main():
    f,e,sv,chi=s.symbols('f e sv chi',positive=True)
    threshold=f*(1+2*f)/(2*sv*(3-2*f*(1+chi)))
    assert s.factor(threshold.subs({f:Q(1,10),chi:Q(1,3)})-s.Rational(9,410)/sv)==0
    ep=Q(3127,1000000)
    assert Q(9,410)/ep>7
    v=s.symbols('v',real=True)
    assert s.expand(s.Rational(1,4)-v*(1-v)-(v-s.Rational(1,2))**2)==0
    # Single transverse Maxwell eigenmode, Z=1. J = A''+omega^2 A.
    t,w=s.symbols('t w',real=True); a=s.Function('a')(t)
    j=s.diff(a,t,2)+w*w*a
    assert s.expand(w*w*a*a-s.diff(a,t)**2-a*j+s.diff(a*s.diff(a,t),t))==0
    # Free periodic mode: nonzero stored energy, zero mean magnetic-electric imbalance.
    A=s.symbols('A',real=True)
    x=A*s.cos(t)
    assert s.integrate(x*x-s.diff(x,t)**2,(t,0,2*s.pi))==0
    # Harmonic drive: in-phase source/field pairing is reactive, not real power.
    k,d,F=s.symbols('k d F',positive=True); omega=s.symbols('omega',positive=True)
    den=(k-omega**2)**2+d*d*omega**2
    assert s.simplify(s.re(F**2/(k-omega**2+s.I*d*omega))-F**2*(k-omega**2)/den)==0
    assert s.simplify(s.re(-s.I*omega*F**2/(k-omega**2-s.I*d*omega))-d*omega**2*F**2/den)==0
    # W29 DC rectification: mean backreaction can reverse the direct receiver sign.
    H,T,r,K,amp=s.symbols('H T r K amp',real=True,nonzero=True)
    mean=-T*amp**2/(4*H)
    assert s.simplify(r*mean+K*amp**2/4-(K-r*T/H)*amp**2/4)==0
    assert (K-r*T/H).subs({K:2,r:2,T:6,H:2})==-4
    c=299792458.;G=6.67430e-11;mu0=1.25663706212e-6
    rate=c*math.sqrt(48*math.pi*G/(mu0*c**4))
    print('PASS 8 symbolic/arithmetic controls; fixed-f static minimum',float(Q(9,410)))
    print('required speed squared',float(Q(9,410)/ep))
    for speed2 in (.05,1.):
        b=1+4*float(ep)*speed2*(1+1/3)
        print('necessary f upper',speed2,12*float(ep)*speed2/(b+math.sqrt(b*b+48*float(ep)*speed2)))
    print('W1530 ideal 1T mixing rate',rate,'first swap seconds',math.pi/rate,'27.5s fraction',(rate*27.5/2)**2)
    print('W69 vacuum mass frequency scale at hypothetical R=1m',.2*c/(2*math.pi))
    print('OPEN actual pump vertex, spectrum, dissipation, nonlinear DC and physical admission')

if __name__=='__main__':main()
