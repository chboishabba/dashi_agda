#!/usr/bin/env python3
"""EP Lemma 30 with the actual unshifted BMOR Corollary 1.2.
Conditional on the closed-count authority and GRH; interval backend trusted.
"""
from fractions import Fraction as F
from mpmath import iv
iv.dps=35
V=iv.mpf
pi=iv.pi
alpha=V('0.577'); a=V(5)/7; la=iv.ln(a); K0=iv.ln(2*pi)

def v(q): return V(q.numerator)/q.denominator

def cell(l,h): return V([v(l).a,v(h).b])

def central(Q,b,k):
    K=Q-K0
    A=a/pi*(la+K-1)+b*(Q+la)+k
    P=(la**2/2+(K-1)*la)/pi-(b*(Q+la+1)+k)/a
    return V(3)/5*A-P

def margin(L,Q,b,k):
    U=iv.exp(alpha*L)+V('9.509'); u=iv.ln(U); K=Q-K0
    return L**2/(6*pi)+(V('.184')*Q-V('.337'))*L+V('1.693')*Q+V('11.946')-central(Q,b,k)-(u**2/2+K*u+K-1)/pi+b/U

# Slope in Q of the margin. Derivative >= .184-alpha/pi >0.
# Check it at log 2 for the first envelope only.
def slope(L,b):
    U=iv.exp(alpha*L)+V('9.509');u=iv.ln(U)
    return V('.184')*L+V('1.693')-((V(3)/5*a-la+u+1)/pi+2*b)
assert (V('.184')-alpha/pi).a>0
assert slope(iv.ln(V(2)),V('.247')).a>0

# For L>=32 use u=alpha L+delta, delta<=9.509 exp(-alpha L).
# For each fixed Q endpoint, |error| is bounded by
# delta*(alpha L+|K|+delta/2)/pi, decreasing beyond 32.
# Drop +b/U. The remaining quadratic is increasing there.
def tail(Q,b,k):
    L=V(32); K=Q-K0; d=V('9.509')*iv.exp(-alpha*L)
    A=(V(1)/6-alpha**2/2)/pi
    B=V('.184')*Q-V('.337')-K*alpha/pi
    C=V('1.693')*Q+V('11.946')-central(Q,b,k)-(K-1)/pi
    assert A.a>0 and (2*A*L+B).a>0
    assert (alpha*L-1).a>0
    m=A*L**2+B*L+C-d*(alpha*L+abs(K)+d/2)/pi
    assert m.a>0,m
    return m.a

# For Q in [0,49] use .298; for Q>=49 use .247.
# Affine Q dependence means only these three endpoint checks.
for q,bs,ks in [(0,'.298','4.358'),(49,'.298','4.358'),(49,'.247','6.894')]:
    Q=V(q);b=V(bs);k=V(ks)
    # rational lower endpoint slightly below log 2 is stronger.
    lo=F(6931471805599453,10**16)
    assert v(lo).b < iv.ln(V(2)).a
    stack=[(lo,F(32),0)]; count=0; minimum=None
    while stack:
        l,h,depth=stack.pop();m=margin(cell(l,h),Q,b,k).a
        if m>0:
            count+=1;minimum=m if minimum is None else min(minimum,m)
        else:
            assert depth<32,(q,l,h,m)
            mid=(l+h)/2;stack.extend(((l,mid,depth+1),(mid,h,depth+1)))
    print('PASS Q',q,'b',bs,'cells',count,'min',minimum,'tail',tail(Q,b,k),flush=True)
print('PASS original Lemma 30 scalar coefficients, all x>=2 and q>=3')
