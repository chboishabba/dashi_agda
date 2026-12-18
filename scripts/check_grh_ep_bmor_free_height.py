"""DASHI / Johl Brown. GRH-only spectral mass majorant for EP Lemma 30.
No BMOR count premise. Directed scalar replay; analytic identities in proof.
"""
from fractions import Fraction as F
import mpmath as mp
iv=mp.iv
iv.dps=40

def I(x):
    f=F(x)
    return iv.mpf(f.numerator)/f.denominator

def box(l,r):
    return iv.mpf([I(l).a,I(r).b])

pi=iv.pi
log=iv.log
exp=iv.exp
b=I('.65'); c=I('.402'); A=I(100000); e=I('.022')
s=I('.577'); D=log(2*pi); a=log(A)
L0=F('0.6931471805599453')
assert I(L0).b<log(I(2)).a
# Exact positive Stieltjes excess coefficient at width b.
z=iv.sqrt(b*b-I('.25'))
coeff=(2*b*iv.atan2(z,I('.5'))+1-z/b)/pi
assert coeff.b<c.a
# Sharp endpoint ratio: (1+t^2)*atan(t)/t increasing for 0<t<=1.
# Derivative numerator t+(t^2-1)*atan(t)>=t^3 via atan(t)<=t.
assert (A*e**3).a>1
# Shifted kernel count: x=T^(-1/3)<=e, w=1/x, d=T*x.
# For epsilon=2/(w-.5)+2/(w+.5), epsilon<=5x.
assert (4/(1-e/2)).b<5
assert ((pi+2)/(pi*(pi-2*e))).b<I('.54').a
assert ((6*(1+e)+pi/2*e*(1+I('1.5')*e))/(pi-2*e)).b<I('2.1').a
assert (e**2*(1+I('1.5')*e)).b<1  # c_height<=H
assert (1-D+a-1).a>0  # R(T)=Q-D+log T-1 positive
assert (exp(s*19)+I('9.509')).b<A.a
assert (exp(s*20)+I('9.509')).a>A.b
assert (log(1+I('9.509')*exp(-s*32))).b<I('.001').a
assert (I('.184')-s/pi).a>0

# Affine conductor slopes. Their L derivatives >= .184-.577/pi.
def U(L): return exp(s*L)+I('9.509')
low_slope=I('.184')*I(L0)+I('1.693')-c-log(U(I(L0))/b)/pi-I('.5')
high_slope=I('.184')*19+I('1.693')-c-(log(U(I(19))/b)+1)/pi-3*e*I('.54')
assert low_slope.a>0 and high_slope.a>0
assert log(I(3)).a>1
print('positive conductor slopes',low_slope,high_slope)

# Evaluate at Q=1, which suffices by the positive slopes.
Q=I(1); K=Q-D

def mass(w): return K+log(w+I('1.5'))+2/(w-I('.5'))
def primitive(w):
    l=log(w)
    return (K*l+l*l/2-I('1.5')/w+4*log(2-1/w))/pi

def target(L): return L*L/(6*pi)+(I('.184')*Q-I('.337'))*L+I('1.693')*Q+I('11.946')
# High normalized error E(T)=T^(-1/3)(.54 R(T)+2.1).
# E(U)+int_A^U E(t)/t <= 3*A^(-1/3)(.54(R(A)+3)+2.1).
err=3*e*(I('.54')*(K+a+2)+I('2.1'))
base=c*mass(b)+primitive(A)-primitive(b)-(a*a/2+(K-1)*a)/pi+err

def margin(L,high):
    u=U(L);l=log(u)
    if high: H=base+(l*l/2+K*l+K-1)/pi
    else: H=c*mass(b)+primitive(u)-primitive(b)+I('.5')*mass(u)
    return target(L)-H

for high,lo,hi in [(False,L0,F(20)),(True,F(19),F(32))]:
    todo=[(lo,hi,0)]; count=0; depth=0; minimum=100.
    while todo:
        l,r,d=todo.pop();m=margin(box(l,r),high)
        if m.a>0:
            count+=1;depth=max(depth,d);minimum=min(minimum,float(m.a));continue
        assert d<24,(high,l,r,m)
        mid=(l+r)/2;todo.extend([(l,mid,d+1),(mid,r,d+1)])
    print(f'PASS high={high} cells={count} max_depth={depth} min_margin={minimum:.9g}')
# High branch L>=32, log U <= .577 L+.001, K+log U>0.
l0=I(32); u0=s*l0+I('.001')
assert (K+s*l0).a>0
z0=target(l0)-base-(u0*u0/2+K*u0+K-1)/pi
z1=2*l0/(6*pi)+I('.184')*Q-I('.337')-s*(u0+K)/pi
z2=1/(6*pi)-s*s/(2*pi)
assert min(z0.a,z1.a,z2.a)>0
print('PASS infinite tail coefficients',z0,z1,z2)
print('PASS all q>=3, x>=2 scalar height budgets; no BMOR count input')
