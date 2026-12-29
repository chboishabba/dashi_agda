#!/usr/bin/env python3
"""EP1 scalar and paired PV replay (DASHI integration; EP arXiv:2003.01925v4).
Exact rational checks plus numerical diagnostics, not a Lean receipt.
"""
from fractions import Fraction as F
from math import factorial
import sympy as s
import mpmath as mp

# Directed log enclosures for positive rational arguments.
def log_bounds(x, n=128):
    if x < 1:
        l,h=log_bounds(1/x,n)
        return -h,-l
    z=(x-1)/(x+1)
    lo=2*sum((z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
    return lo,lo+2*z**(2*n+1)/(F(2*n+1)*(1-z*z))

paired=0
for denominator in (8,16,32):
    for j in range(1,denominator):
        u=F(j,denominator)
        al,ah=log_bounds(1+u)
        bl,bh=log_bounds(1/(1-u))
        assert al>0 and bl>0
        assert u/(1+u)<=al<=ah<=u
        assert u<=bl<=bh<=u/(1-u)
        assert 0<=1/ah-1/bl<=1/al-1/bh<=2
        paired+=1
l0,l1=log_bounds(F(2))
assert l0>F('.69314718') and l1<F('.69314719')
assert 1/l0<F('1.45') and l0>F('.45')
assert F('2.7')/4>F('.67') and F('2.7')**2/64>F('.113')
assert F('2.3')*F('.113')>=F('.25') and F('.6')*F('.67')>=F('.4')
assert F('2.72')**12<400000<F('2.7')**13
assert sum(F(1,factorial(k)) for k in range(8))>F('2.7')

Q=s.symbols('Q',nonnegative=True); r=s.Rational
B=r('.184')*Q+r('8.250'); C=r('5.314')*Q+r('125.7442')
D=r('5.048')*Q**2+r('109.573')*Q+r('725.316'); E=r('2.015')*Q+r('.5')
R=r('4.179')*Q+r('108.563'); l=r('0.693147')
checks=[r('6.05')*Q+r('158.745')-(C+4*B),r('5.048')*Q**2+r('152.085')*Q+r('1731.270')-(D+8*C),r('5.254')*Q**2+r('121.765')*Q+r('939.260')-(C/l+D/(2*l*l)),4*B+2*C-(r('11.364')*Q+r('284.488')),8*C+2*D-(r('10.096')*Q**2+r('261.658')*Q+r('2456.585')),r('80.768')*Q**2+r('1753.168')*Q+r('11605.056')-16*D,3*Q+3-(r('1.45')*E+r('1.45'))]
for p in checks:
    assert all(v>=0 for v in s.Poly(p,Q).all_coeffs())
P=r('11.364')*Q+r('284.488')-3*E
Z=r('10.096')*Q**2+r('261.658')*Q+r('2456.585')
rem=s.expand(3*Q+3+r('1.45')*R-r('.67')*P-r('.113')*Z)
assert all(v>0 for v in s.Poly(-r('300')-rem,Q).all_coeffs())
assert r('263.886')-r('108.563')-r('.5')*13>0
U=s.symbols('U',nonnegative=True)
for lead in (r('1.858'),r('.603')):
    p=lead*Q**2-r('.5')*Q-r('3.937')
    assert all(v>0 for v in s.Poly(p.subs(Q,U+12),U).all_coeffs())
print('PASS',paired,'directed rational paired-log controls, 7 coefficient comparisons, 3 R1 regions')
print('signed remainder:',rem)

mp.mp.dps=45
pv=0
for x in map(mp.mpf,('2','3','3.001','3.99','4','10','100','10000')):
    for j in (1,2,4,8,12,20):
        e=mp.mpf(10)**(-j)
        truncated=mp.li(1-e)+mp.li(x)-mp.li(1+e)
        assert abs(truncated-mp.li(x))<=2*e
        pv+=1
assert 0<mp.li(2)<2
assert (2/mp.log(2)-mp.li(2))/2<mp.mpf('1.45')
ls=[mp.log(mp.mpf(x)) for x in ('3','3.001','3.2','3.5','3.99','4','4.01','8')]+[mp.mpf(i)/5 for i in range(11,61)]+[mp.mpf(i) for i in (16,24,32,64,100,500)]
ints=0; scalars=0; small=0
l=mp.log(2)
for L in ls:
    X=mp.exp(L/2); Y=mp.exp(L/4)
    I=[mp.quad(lambda v:mp.exp(v/2)/v**k,[l,L]) for k in (1,2,3)]
    J=[Y*(mp.log(L/2)-mp.log(l))+4*(X-Y)/L,Y*(1/l-2/L)+8*(X-Y)/L**2,Y*(1/(2*l*l)-2/L**2)+16*(X-Y)/L**3]
    for a,b in zip(I,J):
        assert a<=b
        ints+=1
        if L<mp.log(4): small+=1
    assert Y/L>=mp.mpf('.67') and Y/L**2>=mp.mpf('.113') and mp.log(L)<=3*Y/L
    for Q in map(mp.mpf,('0','1','3','10','100','1000','1000000')):
        for phi in (2,10,100000):
            A=1/(8*mp.pi*phi)+1/(6*mp.pi)
            B=mp.mpf('.184')*Q+mp.mpf('8.250'); C=mp.mpf('5.314')*Q+mp.mpf('125.7442')
            D=mp.mpf('5.048')*Q**2+mp.mpf('109.573')*Q+mp.mpf('725.316'); E=mp.mpf('2.015')*Q+mp.mpf('.5'); R=mp.mpf('4.179')*Q+mp.mpf('108.563')
            endpoint=A*X*L+B*X+C*X/L+D*X/L**2+E+R/L
            common=endpoint+2*A*(X-mp.sqrt(2))+E*(mp.log(L)-mp.log(l))+R*(1/l-1/L)+mp.mpf('1.45')
            upper=common+B*J[0]+C*J[1]+D*J[2]
            target=A*X*L+(mp.mpf('.184')*Q+mp.mpf('8.396'))*X+(mp.mpf('6.05')*Q+mp.mpf('158.745'))*X/L+(mp.mpf('5.048')*Q**2+mp.mpf('152.085')*Q+mp.mpf('1731.270'))*X/L**2+B*Y*mp.log(L)+(mp.mpf('5.254')*Q**2+mp.mpf('121.765')*Q+mp.mpf('939.260'))*Y+(mp.mpf('80.768')*Q**2+mp.mpf('1753.168')*Q+mp.mpf('11605.056'))*X/L**3-mp.mpf('237.934')
            assert upper<target
            scalars+=1
print('PASS',pv,'PV truncations,',ints,'split integral checks (',small,'below four),',scalars,'strict EP1 scalar comparisons')
