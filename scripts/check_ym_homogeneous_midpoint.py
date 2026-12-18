"""TG69 reduced homogeneous SU(2) controls; not full Wilson integration."""
import itertools
import math
import sympy as S

n = 0
def check(x):
    global n
    assert x
    n += 1

# Exact quaternion plaquette identity, with unit constraints applied last.
a0,b0,*v = S.symbols('a0 b0 a1 a2 a3 b1 b2 b3', real=True)
a,b = S.Matrix(v[:3]), S.Matrix(v[3:])
def mul(q,r):
    x,u=q; y,w=r
    return x*y-u.dot(w), x*w+y*u+u.cross(w)
p=mul(mul(mul((a0,a),(b0,b)),(a0,-a)),(b0,-b))[0]
check(S.expand(p-(a0*a0+a.dot(a))*(b0*b0+b.dot(b))+2*a.cross(b).dot(a.cross(b)))==0)
# Radial Gaussian trial on R^9, V angular mean r^4/11.
z=S.symbols('z',positive=True)
m=lambda k:S.rf(S.Rational(9,2),k)/z**k
mu=m(1); var=S.simplify(m(2)-mu**2)
check(S.simplify(var-9/(2*z*z))==0)
check(S.simplify(m(2)/11-9/(4*z*z))==0)
check(S.simplify((m(3)-mu*m(2))/(11*S.sqrt(var))-3*S.sqrt(2)/(2*z*z))==0)
check(S.simplify((m(4)-2*mu*m(3)+mu**2*m(2))/(11*var)-21/(4*z*z))==0)
# Kinetic matrix via radial differentiation: P0=1, P1=(r^2-mu)/sqrt(var).
x=S.symbols('x',real=True)
polys=[1,(x-mu)/S.sqrt(var)]
def expect(poly):
    return S.simplify(sum(c*m(k[0]) for k,c in S.Poly(S.expand(poly),x).terms()))
K=S.Matrix(2,2,lambda i,j:expect(x*(2*S.diff(polys[i],x)-z*polys[i])*(2*S.diff(polys[j],x)-z*polys[j])/2))
check(S.simplify(K-S.Matrix([[9*z/4,-3*z/(2*S.sqrt(2))],[-3*z/(2*S.sqrt(2)),13*z/4]]))==S.zeros(2))
# Physical scaling and paired midpoint ratio: exact scalar kernel relation.
p,q=S.symbols('p q',positive=True)
check(S.cancel((p-q)**4/(p*q*(p-q)**2)-(p/q+q/p-2))==0)
# Exact finite spectral controls of the weighted quotient with coherent pads.
from fractions import Fraction as F
for a,b,c in itertools.product(range(1,6),repeat=3):
    lam=[F(a,6),F(b,6),F(c,6)]
    for u,v in itertools.product(range(1,4),repeat=2):
        D=E=R=F(0)
        for i,j in itertools.product(range(3),repeat=2):
            x,y=lam[i],lam[j]; w=x**(2*u)*y**(2*v)*(i+j+1)**2
            d=w*x*y*(x-y)**2
            D+=d; E+=w*(x-y)**4; R+=d*(x/y+y/x-2)
        check(E==R)
        check((D==0)==(E==0))
# Scaling check for a single nonzero transition, fixed physical increment.
for L in [1,2,4,8,16,32,64,128]:
    t=1/L; f=4*math.sinh(t/2)**2
    check(abs(f/t**2-1) <= t*t/10)
print(f'{n} controls PASS (symbolic, exact rational, scalar numerical)')
