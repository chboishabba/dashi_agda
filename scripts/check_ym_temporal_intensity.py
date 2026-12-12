#!/usr/bin/env python3
"""Exact stationary triple controls and continuous SU2 frozen-fibre diagnostics."""
from itertools import product
import sympy as S
import numpy as np
from scipy.integrate import quad
from scipy.special import ive
Q=S.Rational
counts=[0,0]
def ck(x,i=0):
    assert x
    counts[i]+=1

def triple():
    for p0,f0,l,m in product([(1,2,3),(1,1,1),(2,3,5)],[(1,0,-1),(3,-2,1)], [Q(1,5),Q(2,5),Q(3,5),Q(9,10)],[Q(0),Q(1,10)]):
        p=S.Matrix([Q(x,sum(p0)) for x in p0]); W=S.diag(*p); o=S.ones(3,1); Pi=o*p.T
        ip=lambda x,y:(x.T*W*y)[0]
        f=S.Matrix(f0); f=f-o*ip(o,f); n=ip(f,f)
        P=m*S.eye(3)+(1-m)*Pi+(l-m)*f*f.T*W/n
        if min(P)<=0:continue
        z=S.Matrix([v*v/n-1 for v in f]); I=S.eye(3)
        g=(I+P**2).inv()*P*z
        energy=ip(z,(I-P)*z)
        loss=ip(z,(I-P**2)*(I+P**2).inv()*z)
        direct=sum(p[x]*P[x,y]*P[x,v]*(z[x]-g[y]-g[v])**2 for x,y,v in product(range(3),repeat=3))
        ck(loss==direct); ck(loss<=Q(5,4)*energy)
        for j in range(1,5):
            T=P**j
            for a0 in [(0,1,2),(-3,0,2),(1,1,1)]:
                A=S.Matrix(a0); B=A-o*ip(o,A)
                rhs=sum(p[x]*T[x,y]*T[x,v]*B[x]*f[y]*f[v]/n for x,y,v in product(range(3),repeat=3))
                ck(rhs==l**(2*j)*ip(B,z))
                # conditional mean of central score at the two outer endpoints
                ck(rhs==sum(f[y]*f[v]/n*sum(p[x]*T[x,y]*T[x,v]*B[x] for x in range(3)) for y,v in product(range(3),repeat=2)))
        # additive predictor orthogonality against either endpoint
        for y in range(3):
            ck(sum(p[x]*P[x,y]*P[x,v]*(z[x]-g[y]-g[v]) for x,v in product(range(3),repeat=2))==0)

def fibre():
    # Rotation and radial integration-by-parts, for affine-square intensity.
    for t in (0.2,1.,3.,10.,30.,100.):
        rho=lambda x:np.exp(t*(x-1))*np.sqrt(max(0.,1-x*x))
        integ=lambda F:quad(lambda x:rho(x)*F(x),-1,1,epsabs=1e-11,epsrel=1e-10)[0]
        Z=integ(lambda x:1.); m=integ(lambda x:x)/Z
        ck(abs(m-ive(2,t)/ive(1,t))<1e-10,1)
        for c,a,b in product((0.,.7),(-1.,.4),(-.8,1.2)):
            # F=c+a*x+b*y, E[y|x]=0, E[y²|x]=(1-x²)/3.
            v=lambda x:(1-x*x)/3
            L=lambda x:(c+a*x)**2+b*b*v(x)
            dL=lambda x:2*a*(c+a*x)-2*b*b*x/3
            Jnum=lambda x:quad(lambda y:(y-m)*rho(y),x,1,epsabs=1e-12)[0]
            radial=integ(lambda x:(x-m)*L(x))/Z
            rr=quad(lambda x:Jnum(x)*dL(x),-1,1,epsabs=1e-11)[0]/Z
            ck(abs(radial-rr)<1e-9,1)
            angular=integ(lambda x:2*b*(c+a*x)*v(x))/Z
            # Rn=e_y, Rq=(-y,x,0,0), RF= -a*y+b*x.
            rot=integ(lambda x:2*b*((c+a*x)*x-a*v(x)))/(Z*t)
            ck(abs(angular-rot)<1e-9,1)
    # Anchor: one-link temporal convolution acts on affine coordinate by m(beta).
    # Derivative of that mean is the posterior temporal-force covariance.
    for t in (.2,1.,3.,10.,30.,100.):
        rho=lambda x:np.exp(t*(x-1))*np.sqrt(max(0.,1-x*x))
        Z=quad(rho,-1,1,epsabs=1e-12)[0]
        moment=quad(lambda x:rho(x)*(1-x*x)/3,-1,1,epsabs=1e-12)[0]/Z
        ck(abs(t*moment-ive(2,t)/ive(1,t))<1e-9,1)

if __name__=='__main__':
    triple(); fibre(); print('PASS',counts[0],'exact stationary transfer controls;',counts[1],'continuous SU2 fibre controls')
