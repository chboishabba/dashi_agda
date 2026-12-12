from fractions import Fraction as Q
from itertools import product
import mpmath as mp
mp.mp.dps = 70
count = 0

def T(n,x):
    a,b=1,x
    for _ in range(n): a,b=b,2*x*b-a
    return a

# Exact polynomial evaluation and direct-minus-mirror identity.
for n,q,qt in product(range(1,9),[Q(1,5),Q(3,4),Q(99,100)],[Q(2,3),Q(9,10)]):
    a,b=[Q(1)],[Q(-1),2/qt]
    for _ in range(1,n):
        c=[Q(0)]*(len(b)+1)
        for j,v in enumerate(b): c[j]-=2*v; c[j+1]+=4*v/qt
        for j,v in enumerate(a): c[j]-=v
        a,b=b,c
    for r in (0,1,4):
        L,t,d,k0,k=100,3,2,2,1
        gram=sum(ci*cj*(q**(t+2*k0+(i+j)*k+r)-q**(L-t-d-2*k0-(i+j)*k-r)) for i,ci in enumerate(b) for j,cj in enumerate(b))
        direct=q**(t+2*k0+r)*T(n,2*q**k/qt-1)**2
        mirror=q**(L-t-d-2*k0-r)*T(n,2*q**(-k)/qt-1)**2
        assert gram==direct-mirror
        count+=1

# High precision numerical probes of the analytic pointwise bounds.
for n,W,m,ell in product((1,4,16,64,256),map(mp.mpf,('0.5','2')),map(mp.mpf,('0.3','1','3')),map(mp.mpf,('0.2','1.4'))):
    b=W/4; h=W/(2*n); u=m*mp.mpf('0.75'); alpha=m/10; delta=m/2; rho=mp.exp(-ell*m); eps=mp.mpf('0.01')
    C=4*b+4*n*h*(1+1/mp.sqrt(h*(m-u)))+ell*mp.exp(ell*u)/(1-rho)+ell/(mp.exp(-ell*u)-rho)
    B=ell+2*b+W+4*mp.sqrt(n*W*(1+m/u)/(2*u))
    P=max(C+mp.log(2)/alpha,B+(W*m+mp.log(1/eps))/u,2*W+ell)+1
    def p(E): return mp.exp(-b*E)*mp.chebyt(n,2*mp.exp(h*(m-E))-1)
    A=(mp.exp(-ell*delta)-rho)*p(delta)**2
    for E in (m*mp.mpf('0.000001'),alpha,delta,u,m,2*m,10*m,100*m):
        D=(mp.exp(-ell*E)-rho)*p(E)**2
        mir=mp.exp(-P*E)*(mp.exp(ell*E)-rho)*p(-E)**2
        if E<=u: assert mir<=D*mp.exp(-(P-C)*E); assert D-mir>=0
        if alpha<=E<=delta: assert D-mir>=A/2
        if E>=u: assert mir<=eps
        assert D-mir>=-(rho+eps)
        count+=1
print(f'{count} controls PASS (144 exact rational identities; remainder high-precision numerical probes)')
