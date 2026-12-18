"""Johl Brown / DASHI: EP Lemma 30, hybrid real-width mass and high BMOR.
Outward mpmath.iv comparisons, exact polynomial tail. No zero census.
Conditional on GRH, actual reflected mass and analytical BMOR ell>=6.
"""
from fractions import Fraction as F
import mpmath as mp
import sympy as sp
iv=mp.iv
iv.dps=40

def I(x):
    f=F(x)
    return iv.mpf(f.numerator)/f.denominator

def bounds(a,b):
    return iv.mpf([I(a).a,I(b).b])

pi=iv.pi
log=iv.log
exp=iv.exp
A=I(850)
c=I('0.71')
b=I('.298')
k=I('4.358')
D=log(2*pi)
assert (2*pi*exp(6)).b < I(2556).a
assert (2*pi*exp(6)).b < I(F(19000,7)).a
assert (I(F(2,3))+(1-iv.sqrt(3)/2)/pi).b<c.a
assert (2/pi).b<I(F(2,3)).a
assert (exp(I('.577')*12)+I('9.509')).a>A.b
assert (exp(I('.577')*11)+I('9.509')).b<A.a
assert (log(1+I('9.509')*exp(-I('.577')*32))).b<I('.001').a
assert (I(1)/(6*pi)-I('.577')**2/(2*pi)).a>0
assert (I('.184')-I('.577')/pi).a>0
# Use Q endpoints 1,7 instead of log3, log1000. Both branches affine.
def mass(Q,w):
    return Q-D+log(w+I('1.5'))+2/(w-I('.5'))

def integral(Q,w):
    l=log(w)
    return ((Q-D)*l+l*l/2+I('1.5')*(1-1/w)+4*log(2-1/w))/pi

def target(Q,L):
    return L*L/(6*pi)+(I('.184')*Q-I('.337'))*L+I('1.693')*Q+I('11.946')

def lower(Q,L,high):
    U=exp(I('.577')*L)+I('9.509'); u=log(U); K=Q-D
    if not high:
        H=c*mass(Q,I(1))+integral(Q,U)+I(F(2,3))*mass(Q,U)
    else:
        # Endpoint cancellation for the high-height .298 envelope.
        H=c*mass(Q,I(1))+integral(Q,A)+(u*u/2+K*u+K-1)/pi-b/U-((log(A)**2/2+(K-1)*log(A))/pi-(b*(Q+log(A)+1)+k)/A)
    return target(Q,L)-H

count=0;minmargin=100;depth=0
for high,lo,hi in [(False,F('0.6931471805599453'),F(12)),(True,F(11),F(32))]:
    for Q in (I(1),I(7)):
        todo=[(lo,hi,0)]
        while todo:
            l,r,d=todo.pop();m=lower(Q,bounds(l,r),high)
            if m.a>0:
                count+=1;depth=max(depth,d);minmargin=min(minmargin,float(m.a));continue
            assert d<20,(high,l,r,m)
            mid=(l+r)/2;todo.extend([(l,mid,d+1),(mid,r,d+1)])
# Tail L>=32: log U = .577L+delta, 0<=delta<=.001.
# For Q=1,7, K+log U>0, so replace log U by its upper bound.
# Drop -b/U; bound each polynomial coefficient using directed arithmetic.
# Shift L=32+v so all coefficients are positive.
for Q in (I(1),I(7)):
    K=Q-D
    B=c*mass(Q,I(1))+integral(Q,A)-((log(A)**2/2+(K-1)*log(A))/pi-(b*(Q+log(A)+1)+k)/A)
    d=I('.001');s=I('.577');l0=I(32);u0=s*l0+d
    z0=target(Q,l0)-B-(u0*u0/2+K*u0+K-1)/pi
    z1=2*l0/(6*pi)+I('.184')*Q-I('.337')-s*(u0+K)/pi
    z2=1/(6*pi)-s*s/(2*pi)
    assert min(z0.a,z1.a,z2.a)>0,(z0,z1,z2)
    print('tail Q=',Q,'shifted coefficients',z0,z1,z2)
print(f'PASS hybrid_compact_cells={count} max_depth={depth} min_margin={minmargin:.9g} tail_coefficients=6')
# Exact kernel and tail identities, independent symbolic controls.
w,t=sp.symbols('w t',positive=True)
assert sp.cancel(1/(w+sp.I*t)-1/(-w+sp.I*t)-2*w/(w*w+t*t))==0
assert sp.cancel(sp.diff(sp.Rational(3,2)*(1-1/w)+4*sp.log(2-1/w),w)-(sp.Rational(3,2)/w**2+2/(w*(w-sp.Rational(1,2)))))==0
print('PASS exact reflected kernel and real-width integral identities')
# High-conductor branch: both analytical envelopes already hold at 5/7.
# Re-execute the earlier dual count scalar receiver on precisely this domain.
a=I(F(5,7))
def central(Q,b,k):
    K=Q-D; l=log(a)
    return I('.6')*(a/pi*(l+K-1)+b*(Q+l)+k)-(l*l/2+(K-1)*l)/pi+(b*(Q+l+1)+k)/a

def high_margin(Q,L,b,k):
    U=exp(I('.577')*L)+I('9.509');u=log(U);K=Q-D
    return target(Q,L)-central(Q,b,k)-(u*u/2+K*u+K-1)/pi+b/U
count=0;minimum=100;depth=0
for Q,b,k in [(I(6),I('.298'),I('4.358')),(I(49),I('.298'),I('4.358')),(I(49),I('.247'),I('6.894'))]:
    todo=[(F('0.6931471805599453'),F(32),0)]
    while todo:
        l,r,d=todo.pop();m=high_margin(Q,bounds(l,r),b,k)
        if m.a>0:
            count+=1;depth=max(depth,d);minimum=min(minimum,float(m.a));continue
        assert d<24,(Q,l,r,m)
        mid=(l+r)/2;todo.extend([(l,mid,d+1),(mid,r,d+1)])
    K=Q-D;d=I('.001');s=I('.577');l0=I(32);u0=s*l0+d
    z0=target(Q,l0)-central(Q,b,k)-(u0*u0/2+K*u0+K-1)/pi
    z1=2*l0/(6*pi)+I('.184')*Q-I('.337')-s*(u0+K)/pi
    z2=1/(6*pi)-s*s/(2*pi)
    assert min(z0.a,z1.a,z2.a)>0,(z0,z1,z2)
# For Q>=49 the slope of target-envelope is increasing in L, since
# d(log U)/dL <= .577. Check the lower endpoint, then extend all Q.
L=I('0.6931471805599453');U=exp(I('.577')*L)+I('9.509')
slope=I('.184')*L+I('1.693')-(I('.6')*a-log(a)+log(U)+1)/pi-2*I('.247')
assert slope.a>0
assert log(I(3)).a>I(1).b and log(I(1000)).a>I(6).b and log(I(1000)).b<I(7).a
assert I('0.6931471805599453').b<log(I(2)).a
print(f'PASS high_conductor_cells={count} max_depth={depth} min_margin={minimum:.9g} tail_coefficients=9 positive_slope=1')
