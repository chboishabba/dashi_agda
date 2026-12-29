#!/usr/bin/env python3
"""PM52-54: tree portal, partial vacuum and reflected signed return."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import math
import sympy as S
N=0
def ck(x):
    global N
    assert bool(x)
    N+=1
a,b,t,A,B,x,z=S.symbols('a b t A B x z',real=True)
V=a**4+a*a*t*t-2*a*a+b**4+4*b*b*t*t-2*b*b+t**4-2*t*t+2
p=S.Poly(V.subs({a:1+A,b:1+B}),A,B,t)
ck(p.coeff_monomial(A*t*t)==2 and p.coeff_monomial(B*t*t)==8)
ck(p.coeff_monomial(A*A)==4 and p.coeff_monomial(B*B)==4)
ck(S.expand(V.subs({a:S.sqrt(1-t*t/2),b:S.sqrt(1-2*t*t)}))==3*t*t-S.Rational(13,4)*t**4)
ck(-Q(2**2+8**2,16)==-Q(17,4))
portal=-S.Rational(34,1)/(8+z)
ck(portal.subs(z,0)==-S.Rational(17,4)); ck(S.diff(portal,z).subs(z,0)==S.Rational(17,32))
G=S.Matrix([[S.Rational(2,3),S.Rational(1,6)],[S.Rational(1,6),S.Rational(2,3)]])
v=S.Matrix([-S.Rational(1,3)]*2)
ck(G.inv()*v==S.Matrix([-S.Rational(2,5)]*2)); ck((v.T*G.inv()**2*v)[0]==S.Rational(8,25))
# At the natural heavy scale, the restricted one-loop potential is
# strictly increasing in x=t^2 on 0<=x<1/2, even just the a contribution.
lo=48/(64*math.pi**2)-.00090774
ck(lo>0)
for i in range(500):
    xx=i/1000
    deriv=-.00090774+1.5*xx+sum(-2*c*(8-c*xx)*(math.log((8-c*xx)/8)-1)/(64*math.pi**2) for c in (4,16))
    ck(deriv>=lo)
print('partial vacuum derivative floor',lo,'tree portal',float(portal.subs(z,0)))
# Exact finite reflected two-half law, endpoint C, half coordinates (z,x).
# Non-factorizing half law, with both copies and actual two-slice Gibbs odds.
rng=Random(369); states=list(product(range(2),repeat=2))
for trial in range(25):
    pi=[Q(2,5),Q(3,5)]; raw=[[rng.randrange(1,9) for _ in states] for c in range(2)]
    p=[[Q(w,sum(row)) for w in row] for row in raw]
    V=[[Q(rng.randrange(-5,6),3) for _ in states] for c in range(2)]
    K=[[Q(rng.randrange(-6,7),5) for _ in states] for c in range(2)]
    f=[sum(w*v for w,v in zip(p[c],V[c])) for c in range(2)]
    k=[sum(w*v for w,v in zip(p[c],K[c])) for c in range(2)]
    D=sum(pi[c]*f[c]**2 for c in range(2)); meanK=sum(pi[c]*k[c] for c in range(2))
    J=[Q(0),Q(0)]; direct=Q(0); total=Q(0); local=Q(0)
    for c,d,i,j in product(range(2),range(2),range(4),range(4)):
        zi,xi=states[i]; zj,xj=states[j]; ii=2*zi+xj; jj=2*zj+xi
        w=p[c][i]*p[d][j]; ww=p[c][ii]*p[d][jj]; susc=4*w*ww/(w+ww)**2
        dv=V[c][i]-V[c][ii]; du=V[d][j]-V[d][jj]
        k1=(K[c][i]-K[c][ii]-K[d][j]+K[d][jj])/2
        J[c]+=pi[d]*w*dv*k1*susc
        local+=pi[c]*pi[d]*w*(dv*f[c]-du*f[d])*k1*susc/2
        for l,m in product(range(4),repeat=2):
            w2=pi[c]*pi[d]*w*p[c][l]*p[d][m]
            F1=(dv*V[c][l]-du*V[d][m])/2
            direct+=w2*F1*k1*susc
            total+=w2*(V[c][i]*V[c][l]-V[d][j]*V[d][m])*(K[c][i]-K[d][j])/2
    ck(direct==local==sum(pi[c]*f[c]*J[c] for c in range(2)))
    ck(direct**2<=D*sum(pi[c]*J[c]**2 for c in range(2)))
    cov=[sum(p[c][i]*V[c][i]*K[c][i] for i in range(4))-f[c]*k[c] for c in range(2)]
    ck(total==sum(pi[c]*(f[c]*cov[c]+f[c]**2*(k[c]-meanK)) for c in range(2)))
# Actual positive reversible two-state transfer, fixed rho and growing pads.
rho=Q(1,2)
for j in range(1,13):
    L=2*j+1; Z=1+rho**(2*L)
    def T(n,x,y):return (1+rho**n*x*y)/2
    D=Q(0)
    for x,y in product((-1,1),repeat=2):
        den=T(L,x,y)
        f=sum(u*(T(j,x,u)*T(j+1,u,y)-T(j+1,x,u)*T(j,u,y)) for u in (-1,1))/den
        ck(f==(1-rho)*rho**j*(x-y)/(1+rho**L*x*y))
        D+=den**2*f*f/Z
    ck(D==2*(1-rho)**2*rho**(2*j)/Z)
    raw=2*(1-(rho+rho**(2*L-1))/Z)
    ck(raw>Q(1,2)); ck(raw/D>2**j)
print('fixed transfer raw derivative squared / D at j=12',float(raw/D))
print(N,'checks PASS')
