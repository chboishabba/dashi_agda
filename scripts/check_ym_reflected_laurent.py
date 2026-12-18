"""Reflected BC5 window. Rational controls, no equilibrium simulation."""
from fractions import Fraction as Q
from math import comb
from itertools import product
import sympy as sp

checks = 0
def ck(ok):
    global checks
    assert ok
    checks += 1

def coeff(m,sign):
    # b_k=(-1)^k [y^k] error
    b={k:Q(2*(comb(4*m,2*m+2*k)+sign*(-1)**abs(k)*comb(2*m,m+k)),16**m)
       for k in range(-m,m+1)}
    ck(min(b.values())>=0 and sum(b.values())==1)
    ck(sum(k*k*p for k,p in b.items())==Q(m,4))
    d={k:sum(p*(r-abs(k)) for r,p in b.items() if r>abs(k))
       for k in range(-m-1,m+2)}
    a={k:(-1)**(abs(k)+1)*(d[k-1]+2*d[k]+d[k+1]) for k in b}
    ck(sum(map(abs,a.values()))==Q(m,2))
    ck(sum(a.values())==0 and all(a[k]==a[-k] for k in b))
    return b,a

def ev(a,y):
    return sum(p*y**k for k,p in a.items())

y=sp.Symbol('y',positive=True)
for m,sgn in product(range(2,9),[1,-1]):
    b,a=coeff(m,sgn)
    x=(y-1)**2/(4*y)
    E=sp.Rational(2,4**m)*(1+x)**m*(sp.chebyshevt(m,(1-x)/(1+x))+sgn)
    ck(sp.cancel(E-ev(b,-y))==0)
    ck(sp.cancel(ev(a,y)-x/(1+x)*(1-E))==0)
print('symbolic checkpoint',checks,flush=True)
for m in range(2,25):
    _,lo=coeff(m,1)
    _,hi=coeff(m,-1)
    for y in [Q(1,100),Q(1,4),Q(1,2),Q(2,3),Q(99,100),Q(1)]:
        t=((1-y)/(1+y))**2
        l,h=ev(lo,y),ev(hi,y)
        ck(l<=t<=h)
        ck((h-l)*y**m==4*t*((1+y)**2/16)**m)
        ck((h-l)*y**m<=Q(4,4**m))
        for j,J in [(m,0),(2*m,0),(2*m,5),(3*m,7)]:
            D=lambda k:y**(j+k)+y**(j+J-k)
            L=sum(p*D(k) for k,p in lo.items())
            U=sum(p*D(k) for k,p in hi.items())
            ck(L<=D(0)*t<=U)
            ck(U-L<=Q(8,4**m*m*m))
            if j>=2*m:
                # TG119 relative to the norm of X, after squaring
                c0=sp.chebyshevt(m,1-2*sp.Rational(t.numerator,t.denominator))
                err=Q(2,4**m)*(1/(1-t))**m*Q(c0)
                ck(D(0)*t*err**2<=Q(8,16**m*4*m*m))
print('folded checkpoint',checks,flush=True)
# Explicit two-arc transfer trace with a noncommuting multiplication.
for m in range(2,9):
    _,lo=coeff(m,1)
    _,hi=coeff(m,-1)
    for n in [3,6,12,24]:
        lam=1-Q(1,n*n)
        b=2*n
        j=2*m
        M=(2*j+7)*b
        C=lambda k:(lam**((j+k)*b)+lam**(M-(j+k)*b))/(1+lam**M)
        D=lambda k:C(k)-2*C(k+1)+C(k+2)
        t=((1-lam**b)/(1+lam**b))**2
        ck(D(0)>0)
        ck(sum(p*D(k) for k,p in lo.items())<=D(0)*t<=sum(p*D(k) for k,p in hi.items()))
        ck(t<=Q(4,n*n))
        ck((D(-1)-2*D(0)+D(1))/D(0)==4*t/(1-t))
# A signed lower functional really can be negative.
ck(ev(coeff(3,1)[1],Q(1,100))<0)
print(checks,'exact checks PASS')
# Retained autocorrelation, arbitrary periodic arrays without reflection positivity.
for m in range(2,13):
    b,a=coeff(m,1)
    n=4*m+7
    h=[(i**3+5*i+11*m)%23-11 for i in range(n)]
    def corr(f,k):
        return sum(v*f[(i+k)%n] for i,v in enumerate(f))
    def D(k):
        return corr(h,k)-2*corr(h,k+1)+corr(h,k+2)
    e=[h[i-1]-2*h[i]+h[(i+1)%n] for i in range(n)]
    W=[[sum((-1)**l*e[(i+l)%n] for l in range(r)) for i in range(n)]
       for r in range(1,m+1)]
    for j in range(n):
        ck(sum(p*D(j+k) for k,p in a.items())==
           sum(b[r]*corr(w,j+1) for r,w in enumerate(W,1)))
print(checks,'total including retained autocorrelation PASS')
