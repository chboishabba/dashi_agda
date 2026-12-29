"""Exact rational replay of BMOR Prop 3.2, conditional on shifted Stirling remainder.
Use h=2/T and normalized arctan/log to remove cancellation at infinity.
"""
from fractions import Fraction as Q
from math import isqrt
N=18

def atan_small(t):
    assert abs(t)<=Q(1,2)
    a=sum(((-1)**j*t**(2*j+1)/Q(2*j+1) for j in range(N)),Q(0))
    b=a+(-1)**N*t**(2*N+1)/Q(2*N+1)
    return min(a,b),max(a,b)
a,b=atan_small(Q(1,5)); c,d=atan_small(Q(1,239))
PLO,PHI=16*a-4*d,16*b-4*c

def atan(t):
    assert t>=0
    if t<=Q(1,2): return atan_small(t)
    if t>1:
        a,b=atan(1/t)
        return PLO/2-b,PHI/2-a
    a,b=atan_small((t-1)/(t+1))
    return PLO/4+a,PHI/4+b

def logcore(t):
    z=(t-1)/(t+1)
    assert 0<=z<=Q(1,3)
    a=2*sum((z**(2*j+1)/Q(2*j+1) for j in range(N)),Q(0))
    return a,a+2*z**(2*N+1)/(Q(2*N+1)*(1-z*z))
L2,H2=logcore(Q(2))

def log1p(t):
    x=1+t;k=0
    while x>=2: x/=2;k+=1
    a,b=logcore(x)
    return a+k*L2,b+k*H2

def A(z,h):
    if h==0:return z,z
    if z*h<=Q(1,2):
        a,b=atan_small(z*h)
    else:a,b=atan(z*h)
    return a/h,b/h

def B(z,h):
    if h==0:return z*z,z*z
    w=(z*h)**2
    if w<=Q(1,4):
        a=sum(((-1)**j*w**(j+1)/Q(j+1) for j in range(N)),Q(0))
        b=a+(-1)**N*w**(N+1)/Q(N+1)
        return min(a,b)/h**2,max(a,b)/h**2
    a,b=log1p(w)
    return a/h**2,b/h**2

# A, B decrease in h by integral representation, 1/(1+z^2 h^2) too.
# Round every component outwards to avoid huge rational accumulations.
SCALE=10**14
def down(t):return Q(t.numerator*SCALE//t.denominator,SCALE)
def up(t):return -down(-t)
def endpoints(f,z,l,h):return down(f(z,h)[0]),up(f(z,l)[1])

def bound(a,l,h):
    x=Q(1,4)+Q(a,2);z=x+2
    al,ah=endpoints(A,z,l,h);bl,bh=endpoints(B,z,l,h)
    cl,ch=endpoints(A,x,l,h);dl,dh=endpoints(A,x+1,l,h)
    lo=-(x+Q(3,2))*ah-Q(1,12)/(1+z*z*l*l)+bl/2+cl+dl
    hi=-(x+Q(3,2))*al-Q(1,12)/(1+z*z*h*h)+bh/2+ch+dh
    # remainder in T*g <= (4/pi)*(4+3*pi)/1440*h^2/(1+z^2*h^2)^{3/2}
    # bound h^2/(1+z^2 h^2) at h and the inverse square root at l.
    w=1+z*z*l*l
    sqrtlo=Q(isqrt(w.numerator*SCALE*SCALE//w.denominator),SCALE)
    rem=(4+3*PHI)/1440*h*h/((1+z*z*h*h)*sqrtlo)
    return 4/PLO*(max(abs(lo),abs(hi))+rem)

for a in (0,1):
    stack=[(Q(0),Q(14,5),0)]; leaves=0;depth=0
    while stack:
        l,h,k=stack.pop()
        if bound(a,l,h)<=Q(2-a,50):leaves+=1;depth=max(depth,k)
        else:
            assert k<24,(a,l,h,float(bound(a,l,h)))
            mid=(l+h)/2;stack.extend(((l,mid,k+1),(mid,h,k+1)))
    print('PASS parity',a,'intervals',leaves,'depth',depth,flush=True)
print('PASS |T*g(a,T)| <= (2-a)/50 for T>=5/7; conditional on original Stirling remainder')
