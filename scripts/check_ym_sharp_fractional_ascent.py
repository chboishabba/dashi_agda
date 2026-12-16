#!/usr/bin/env python3
"""TG171: certified scalar basin of the previously adopted fractional ascent.
This does not evaluate the Wilson partition function or certify a physical gap.
"""
from fractions import Fraction as Q
from math import factorial
import sympy as s

checks = 0
SCALE = 10**40

def check(condition):
    global checks
    assert condition
    checks += 1


def outward(lo, hi):
    assert lo <= hi
    return Q((lo*SCALE).__floor__(), SCALE), Q((hi*SCALE).__ceil__(), SCALE)


def log_unit(x, terms=48):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    p = sum((2*z**(2*i+1)/Q(2*i+1) for i in range(terms)), Q(0))
    tail = 2*z**(2*terms+1)/(Q(2*terms+1)*(1-z*z))
    return outward(p, p+tail)


LOG2 = log_unit(Q(2))


def log_bound(x):
    assert x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x > 2:
        x /= 2
        k += 1
    l,h = log_unit(x)
    if k >= 0:
        return outward(l+k*LOG2[0], h+k*LOG2[1])
    return outward(l+k*LOG2[1], h+k*LOG2[0])


def exp_bound(x, terms=24):
    assert 0 <= x <= 4
    p = sum((x**i/Q(factorial(i)) for i in range(terms+1)), Q(0))
    tail = x**(terms+1)/Q(factorial(terms+1))/(1-x/Q(terms+2))
    return outward(p,p+tail)


def g_bound(d):
    l,h = log_bound(d)
    u,v = log_bound(1+d)
    a = 6*(1+d)/d
    return outward(l+a*u,h+a*v)


def gain_bound(k,d):
    a = (2*k-1)**3
    l,h = log_bound(1+d)
    u = exp_bound(a*l)[0]-1
    v = exp_bound(a*h)[1]-1
    l2,h2 = log_bound(d)
    return outward(k*log_bound(u)[0]-h2,k*log_bound(v)[1]-l2)

# Exact derivative identities for the convexity lower bound.
k,d=s.symbols('k d',positive=True)
a=(2*k-1)**3
check(s.simplify(2*s.diff(a,k)+k*s.diff(a,k,2)-k*s.diff(a,k)**2/a-12*(2*k-1)*(k-1))==0)
check(s.simplify(s.diff(s.log(d)+6*(1+d)*s.log(1+d)/d,d)-(1/d+6*(d-s.log(1+d))/d**2))==0)
check(s.simplify(s.diff(2*d/(1+d)**2,d)-2*(1-d)/(1+d)**3)==0)
# Rational log/exp enclosures, including the power-map endpoint gain.
dlo,dhi=Q(2460537,10**9),Q(2460538,10**9)
check(g_bound(dlo)[1] < 0)
check(g_bound(dhi)[0] > 0)
purity=lambda d:2*d/(1+d)**2
check(Q(4896946,10**9)<purity(dlo))
check(purity(dhi)<Q(4896951,10**9))
d0=Q(1,410); delta0=Q(1,207)
check(delta0/(1-delta0)<1)
check(delta0<purity(d0))
check(delta0>Q(1,256))
kl,ku=Q(41,40),Q(513,500); c=Q(3,20000)
check(gain_bound(kl,d0)[1] < -c)
check(gain_bound(ku,d0)[1] < -c)
# Rounding guard and uniform scale bound. Recurrence is a lower bound on
# log(d0/D_j), valid without ever dividing by an actual vanishing D.
for T in range(2000,22000,2):
    nxt=2*((41*T+79)//80)
    check(nxt%2==0 and kl<=Q(nxt,T)<=ku)
u=Q(0)
for j in range(252):
    u=kl*u+c
    check(u==c*(kl**(j+1)-1)/(kl-1))
check(u>3)
check(sum(Q(3)**i/Q(factorial(i)) for i in range(10))>20)
check(d0/20<Q(1,8192))
check(ku**252<645)
# The previous TG170 required reference payment is smaller on the relaxed
# INITIAL scale (not a change of the final theorem's threshold).
psi=log_bound(Q(207,206))
check(psi[1]<Q(484263,10**8))
check(Q(11910037,10**7)-psi[1]>Q(118616,10**5))
check(delta0/Q(1,4098)>19)
print('critical D bracket:',float(dlo),float(dhi))
print('critical purity-defect bracket:',float(purity(dlo)),float(purity(dhi)))
print('certified endpoint log gains:',*[tuple(float(x) for x in gain_bound(k,d0)) for k in (kl,ku)])
print('lower log contraction after 252 steps:',float(u),'scale factor upper:',float(ku**252))
print(f'{checks} exact rational/symbolic assertions PASS')
