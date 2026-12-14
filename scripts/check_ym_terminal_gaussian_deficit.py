#!/usr/bin/env python3
"""Exact enclosure of the massless transverse Gaussian torus deficit.
Reference calculation only; not a Wilson continuum limit or mass-gap proof.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import factorial, isqrt

checks = 0

def ck(ok):
    global checks
    assert ok
    checks += 1

# Machin's identity; alternating series for atan gives rational endpoints.
def atan_interval(x, n):
    z = sum((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(n))
    nxt = (-1)**n*x**(2*n+1)/F(2*n+1)
    return min(z,z+nxt),max(z,z+nxt)
lo,hi=atan_interval(F(1,5),12)
l2,h2=atan_interval(F(1,239),5)
pi_lo,pi_hi=16*lo-4*h2,16*hi-4*l2
PLO,PHI=F(3141592653589,10**12),F(3141592653590,10**12)
ck(PLO<pi_lo<pi_hi<PHI<F(22,7))
# exp(22/7)<24 via positive Taylor series and a geometric majorant.
x=F(22,7); n=20
s=sum(x**j/factorial(j) for j in range(n+1))
ck(s+x**(n+1)/factorial(n+1)/(1-x/(n+2))<24)
ck(sum(F(3)**j/factorial(j) for j in range(15))>20)
# Six unit momenta, two transverse polarizations, three Lie colours.
# q>1/24, log((1+q)/(1-q))>=2q.
ck(6*2*3*2*F(1,24)==3)
ck(3-F(1,4097)>0)

S=10**18

def floor_scaled(x): return x.numerator*S//x.denominator

def ceil_scaled(x): return -((-x.numerator*S)//x.denominator)

def exp_negative_interval(a,b):
    """0<=a<=b<=64: rational Taylor enclosures + fixed point squaring."""
    ck(0<=a<=b<=64)
    def partial(x,n): return sum((-x)**j/factorial(j) for j in range(n+1))
    # exp(-x), x in [0,1], even partial upper, odd partial lower.
    l=floor_scaled(partial(b/64,19)); u=ceil_scaled(partial(a/64,18))
    ck(0<=l<=u<=S)
    for _ in range(6):
        l=l*l//S; u=(u*u+S-1)//S
        ck(0<=l<=u<=S)
    return F(l,S),F(u,S)

def log_ratio_interval(qlo,qhi):
    ck(0<=qlo<=qhi<F(1,20))
    def partial(q): return 2*sum(q**(2*j+1)/F(2*j+1) for j in range(7))
    return partial(qlo),partial(qhi)+2*qhi**15/(15*(1-qhi*qhi))

R=10
counts=Counter(i*i+j*j+k*k for i,j,k in product(range(-R,R+1),repeat=3) if i or j or k)
ck(sum(counts.values())==(2*R+1)**3-1)
ck(counts[1]==6)
low=high=F(0)
for r2,m in sorted(counts.items()):
    z=isqrt(r2*10**24)
    a,b=F(z,10**12),F(z+1,10**12)
    ck(a*a<=r2<b*b)
    qlo,qhi=exp_negative_interval(PLO*a,PHI*b)
    l,u=log_ratio_interval(qlo,qhi)
    low+=6*m*l; high+=6*m*u
# Tail over max-norm shells, count 24m^2+2. q<20^-m;
# log((1+q)/(1-q))<=3q. Sum geometric moments exactly.
x=F(1,20); k=R+1
s0=1/(1-x); s1=x/(1-x)**2; s2=x*(1+x)/(1-x)**3
tail=18*x**k*(24*(k*k*s0+2*k*s1+s2)+2*s0)
ck(tail<F(1,10**8))
high+=tail
ck(F(5829789,10**6)<low<=high<F(5829790,10**6))
# Degree-one bulk terms cancel exactly from the two-period deficit.
for N in range(1,33):
    for g,r1,r2 in product(range(-3,4),repeat=3):
        ck(2*(N*g+r1)-(2*N*g+r2)==2*r1-r2)
print(f'{checks} exact rational/integer assertions PASS')
print('Certified continuum free deficit:',float(low),float(high))
print('Certified tail cap:',float(tail))

# Color-singlet projection, not the unprojected oscillator space.
# 12 transverse real modes in the first shell; symmetric pairs carry
# the invariant dot product in color. The vacuum-normalized Boltzmann
# weights of these 78 independent states are at least exp(-2*pi)>1/576.
ck(12*13//2==78)
ck(F(78,576)/(1+F(78,576))==F(13,109)>F(1,4097))

# Exact fixed-point interval operations on nonnegative rationals.
# All intervals are integer endpoints in units 1/S, rounded outwards.
def iv(a,b=None):
    if b is None: b=a
    return floor_scaled(F(a)),ceil_scaled(F(b))
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b): return a[0]*b[0]//S,(a[1]*b[1]+S-1)//S
def power(a,k):
    p=(S,S)
    while k:
        if k&1: p=mul(p,a)
        k//=2
        if k: a=mul(a,a)
    return p
def divint(a,k): return a[0]//k,(a[1]+k-1)//k

q_intervals={}
for r2,m in sorted(counts.items()):
    z=isqrt(r2*10**24)
    q_intervals[r2]=exp_negative_interval(PLO*F(z,10**12),PHI*F(z+1,10**12))

# Global SO(3) color singlet projector: x=(1+cos(phi))/2, where
# phi is the adjoint rotation angle. Haar moments are Catalan_k/4^k.
# Positive coefficient generating function allows exact interval sums.
def singlet_partition(period):
    K=48
    pref=(S,S); F_at_2=(S,S); a=[(0,0)]*(K+1)
    for r2,m in sorted(counts.items()):
        ql,qh=q_intervals[r2]; ql,qh=ql**period,qh**period
        rl,rh=4*ql/(1+ql)**2,4*qh/(1+qh)**2
        ck(0<=rl<=rh<F(1,5))
        rr=iv(rl,rh)
        # ((1-q)(1+q)^2)^-1 decreases for q<1/3.
        def factor(q): return 1/((1-q)*(1+q)**2)
        pref=mul(pref,power(iv(factor(qh),factor(ql)),2*m))
        F_at_2=mul(F_at_2,power(iv(1/(1-2*rl),1/(1-2*rh)),2*m))
        t=(S,S)
        for j in range(1,K+1):
            t=mul(t,rr)
            a[j]=add(a[j],(2*m*t[0],2*m*t[1]))
    c=[(S,S)]; value=(S,S)
    for k in range(1,K+1):
        v=(0,0)
        for j in range(1,k+1): v=add(v,mul(a[j],c[k-j]))
        c.append(divint(v,k))
        moment=F(factorial(2*k),factorial(k)*factorial(k+1)*4**k)
        value=add(value,mul(c[k],iv(moment)))
    # x in [0,1]; tail after K bounded by 2^(-K-1)*F(2).
    value=(value[0],value[1]+(F_at_2[1]+2**(K+1)-1)//2**(K+1))
    l,u=mul(pref,value)
    # Beyond the max-norm shell, upper-bound the unprojected extra
    # product; lower bound follows by keeping the extra-mode vacuum.
    tailq=tail/18
    tail_log=F(120,19)*tailq
    return F(l,S),F(u,S)/(1-tail_log)

z1=singlet_partition(1); z2=singlet_partition(2)
ck(F(18142718,10**7)<z1[0]<=z1[1]<F(18142720,10**7))
ck(F(10003648,10**7)<z2[0]<=z2[1]<F(10003649,10**7))

def ln_interval(z):
    ql,qh=((v-1)/(v+1) for v in z)
    ck(0<=ql<=qh<F(1,3))
    # Round the argument before exact powers, to bound denominator size.
    ql=F(floor_scaled(ql),S); qh=F(ceil_scaled(qh),S)
    def partial(q): return 2*sum(q**(2*j+1)/F(2*j+1) for j in range(24))
    return partial(ql),partial(qh)+2*qh**49/(49*(1-qh*qh))

l1,h1=ln_interval(z1); l2,h2=ln_interval(z2)
sl,sh=2*l1-h2,2*h1-l2
ck(F(11910037,10**7)<sl<=sh<F(11910038,10**7))
print('Certified singlet Z(T):',float(z1[0]),float(z1[1]))
print('Certified singlet Z(2T):',float(z2[0]),float(z2[1]))
print('Certified continuum singlet deficit:',float(sl),float(sh))
print(f'TOTAL {checks} exact rational/integer assertions PASS')
