"""DASHI exact endpoint certificate for the ACTUAL reflected Gamma defect.
BMOR Lemma 3.4's affine upper envelope, not its auxiliary Stirling E.
All interval arithmetic uses rational numbers and upward integer rounding.
"""
from fractions import Fraction as Q
from math import ceil
import sympy as S

SCALE=10**12
PI_LO=Q(157,50)  # pi > 3.14 by Machin's formula, checked below.
def atan_bounds(t,n):
    z=sum(((-1)**j*t**(2*j+1)/Q(2*j+1) for j in range(n)),Q(0))
    z1=z+(-1)**n*t**(2*n+1)/Q(2*n+1)
    return min(z,z1),max(z,z1)
a,b=atan_bounds(Q(1,5),8); c,d=atan_bounds(Q(1,239),8)
assert 16*a-4*d>PI_LO

# D_n = atan(2*y*p*v^2 / ((p^2+y^2)^2+v^2*(y^2-p^2))).
# atan(u)<=u. The denominator is positive; convexity of this rational
# upper bound in v follows from A-3*C*v^2>0, A=(p^2+y^2)^2,
# C=y^2-p^2: when C>0, A>=8*p^2*C and 8*p^2>=1/2>3*(5/16)^2.
p,y,v,A,C=S.symbols('p y v A C', real=True)
assert S.expand((p*p+y*y)**2-8*p*p*(y*y-p*p)-(y*y-3*p*p)**2)==0
f=v*v/(A+C*v*v)
assert S.simplify(S.diff(f,v,2)-2*A*(A-3*C*v*v)/(A+C*v*v)**3)==0
assert Q(1,2)>3*Q(5,16)**2

# Large-y tail: sum p/(p^2+y^2)^2 <= integral_0^inf + max,
# <= 1/(2*y^2)+1/(2*y^3) by unimodality. For y>=40 the resulting
# upper bound v^2/y*(1+1/y)/(1-v^2/y^2) divided by pi is <1/1024.
Y=Q(40); V=Q(5,16)
assert V*V/Y*(1+1/Y)/(1-V*V/(Y*Y))/PI_LO<Q(1,1024)

N=128

def upper(a,v,lo,hi):
    x=Q(1,4)+Q(a,2)
    l=lo/2; h=hi/2
    p0=N+x
    # For n>=N: denominator >= p^4*(1-v^2/p0^2).
    # Integral from N-1 bounds the decreasing p^-3 tail.
    tail=h*v*v/((N-1+x)**2*(1-v*v/(p0*p0)))
    total=ceil(tail*SCALE)
    for n in range(N):
        p=n+x
        den=(p*p+l*l)**2+v*v*(l*l-p*p)
        assert den>0
        total+=ceil(2*h*p*v*v*SCALE/den)
    return Q(total,SCALE)/PI_LO

def cap(a,d,T):
    return Q((640+216*a)*d-112-39*a,1536*(3*T+3*a-1))+Q(1,1024)

# Affine in d, convex upper bound in d: only endpoints needed.
for a in (0,1):
    for d in (Q(1,4),Q(5,8)):
        stack=[(Q(5,7),Q(80),0)]; leaves=0; depth=0
        while stack:
            lo,hi,k=stack.pop()
            if upper(a,d/2,lo,hi)<=cap(a,d,hi):
                leaves+=1; depth=max(depth,k)
            else:
                assert k<24,(a,d,lo,hi)
                mid=(lo+hi)/2
                stack.extend(((lo,mid,k+1),(mid,hi,k+1)))
        print('PASS parity',a,'d',d,'intervals',leaves,'depth',depth,flush=True)
print('PASS all d in [1/4,5/8], T>=5/7, both parities; actual defect upper envelope')
