#!/usr/bin/env python3
"""Exact rational winding-series bounds; conditional exterior scalar estimate."""
from fractions import Fraction as Q
from math import factorial

# Fixed-point rational intervals, each elementary operation rounded outward.
S=10**30
class I:
    def __init__(self,a,b=None):
        a=Q(a); b=a if b is None else Q(b)
        self.lo=(a*S).__floor__(); self.hi=(b*S).__ceil__()
        assert self.lo<=self.hi
    def bounds(self):return Q(self.lo,S),Q(self.hi,S)
    def __add__(self,o):
        o=cast(o); a,b=self.bounds(); c,d=o.bounds(); return I(a+c,b+d)
    __radd__=__add__
    def __neg__(self):a,b=self.bounds(); return I(-b,-a)
    def __sub__(self,o):return self+-cast(o)
    def __rsub__(self,o):return cast(o)+-self
    def __mul__(self,o):
        o=cast(o); a,b=self.bounds(); c,d=o.bounds(); x=[a*c,a*d,b*c,b*d]; return I(min(x),max(x))
    __rmul__=__mul__
    def __truediv__(self,o):
        a,b=cast(o).bounds(); assert a*b>0; return self*I(1/b,1/a)
    def __rtruediv__(self,o):return cast(o)/self
    def __pow__(self,n):
        assert n>=0; out=I(1)
        for _ in range(n):out=out*self
        return out
    def __repr__(self):return '['+','.join(str(float(v)) for v in self.bounds())+']'
def cast(x):return x if isinstance(x,I) else I(x)
def contained(x,a,b):
    l,h=x.bounds(); assert Q(a)<=l<=h<=Q(b),(x,a,b)

def expneg(x):
    # Alternating Taylor bounds on [0,2], even truncation is upper.
    l,h=x.bounds(); assert 0<=l<=h<=2
    def t(v,n):return sum((-v)**k/Q(factorial(k)) for k in range(n+1))
    return I(t(h,31),t(l,30))

# Decreasing-series integral test for zeta(5).
zeta=sum(Q(1,n**5) for n in range(1,257)); Z=I(zeta+Q(1,4*257**4),zeta+Q(1,4*256**4))
def winding(z):
    # g, g', g'' sums; for n>16 and z in [1.6,1.8], all absolute
    # terms <= 4 n^2 exp(-1.6 n), after n^(k-5) <= 1 (k<=2).
    # n^2 exp(-1.6n) successive ratio <= (18/17)^2 exp(-1.6)<1/4.
    contained(z,'1.6','1.8'); ez=expneg(z); e16=expneg(I('1.6'))**17
    assert (I(Q(18,17)**2)*expneg(I('1.6'))).bounds()[1]<Q(1,4)
    # Sharper tail: n^(k-5) n^2 <= 1/n for k<=2; 4/17 exp(-1.6n).
    tail=(I(Q(16,51))*e16).bounds()[1]
    out=[I(0),I(0),I(0)]
    for n in range(1,17):
        y=z*n; ey=ez**n
        p=[1+y+y*y/3,-(y+y*y)/3,(y*y-y-1)/3]
        for k in range(3):out[k]+=ey*p[k]*Q(1,n**(5-k))
    return [(v+I(-tail,tail))/Z for v in out]

def tune(z):
    W,Wp,_=winding(z); return W-z*Wp/5-Q(3,4)
# Root bracket for exact series; derivative (4 W' - z W'')/5 <0 near root.
zl=Q('1.69752170'); zh=Q('1.69752173'); z=I(zl,zh)
assert tune(I(zl)).bounds()[0]>0 and tune(I(zh)).bounds()[1]<0
W,Wp,Wpp=winding(z); assert ((4*Wp-z*Wpp)/5).bounds()[1]<0
ell=9-12*W

def J(b):
    W,Wp,Wpp=winding(z*b); K=-9+12*W; Kp=12*z*Wp; Kpp=12*z*z*Wpp
    return ell*b+K/b**4,ell-4*K/b**5+Kp/b**4,20*K/b**6-8*Kp/b**5+Kpp/b**4
J2=J(I(1))[2]; contained(J2,'23.6193','23.6195')
# Exact tuning sets J(1)=J'(1)=0. q in [0,2e-9], f=.1, mu=.2.
alpha=I('0.81649658092772603273','0.81649658092772603274')
assert alpha.bounds()[0]**2<Q(2,3)<alpha.bounds()[1]**2
q=I(0,'0.000000002'); f=Q(1,10); mu=Q(1,5)
bp=alpha/expneg(alpha*q)/f; b=1+(1/expneg(alpha*q)-1)/f
_,_,Jqq=J(b)
# Integrate J'' bounds from exact tuned zero values, to avoid cancellation.
assert Jqq.bounds()[0]>0
bm=b-1; Jp=I(0,(Jqq*bm).bounds()[1]); Jv=I(0,(Jqq*bm*bm/2).bounds()[1]);
fac=mu**2*f*f/(alpha*alpha*J2)*expneg(2*alpha*q)
V=fac*Jv; Vp=fac*(Jp*bp-2*alpha*Jv)
Vpp=fac*(Jqq*bp*bp+Jp*alpha*bp-4*alpha*Jp*bp+4*alpha*alpha*Jv)
contained(V,0,'0.000000000000000001'); contained(Vp,'-0.000000000001','0.0000000001'); contained(Vpp,'0.03999','0.04001')
# Conditional on an exact vacuum exterior with m>=0, 0<=q<=2e-9,
# W in [.999,1.001], |q'|<=1e-9, |r q'|<=1e-7.
# D=W[V''-V+2m/r^3-(1-r^2 V)q'^2+2r q' V'].
Dlo=Q('0.999')*(Q('0.03999')-Q('1e-18')-Q('1e-18')-2*Q('1e-7')*Q('1e-10'))
# c<=1.0001; negative residual loss relative to massive norm.
loss=max(Q(0),(Q('1.0001')*mu**2-Dlo)/mu**2)
assert loss<Q('0.01')
print('exact-series z bracket',z,'J2',J2,'V',V,'Vprime',Vp,'Vsecond',Vpp)
print('conditional exterior loss <=',float(loss),'(background hypotheses not verified)')
print('PASS: rational winding-series enclosure and conditional vacuum lower coefficient')
