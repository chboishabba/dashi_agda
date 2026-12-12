#!/usr/bin/env python3
"""Exact generator algebra, SU2 character/DtN and physical one-loop diagnostics.
Not a full spatial-lattice equilibrium or continuum mass-gap verification.
"""
from fractions import Fraction as Q
from random import Random
import numpy as np
from scipy.integrate import quad
from scipy.special import ive, iv


def rational():
    rng=Random(408); checks=0
    for _ in range(64):
        n=4
        a,b,f,g=([Q(rng.randrange(1,9)) for i in range(n)] for j in range(4))
        J=[[Q(rng.randrange(1,8)) for j in range(n)] for i in range(n)]
        for i in range(n):
            J[i][i]=0
            for j in range(i): J[i][j]=J[j][i]
        def A(v):return [sum(J[i][j]*(v[i]-v[j]) for j in range(n)) for i in range(n)]
        def prod(x,y):return [i*j for i,j in zip(x,y)]
        def dot(x,y):return sum(prod(x,y))
        af,bg=prod(a,f),prod(b,g)
        # N derivative when a'=-Aa, b'=Ab and (af)'=-A(af).
        deriv=dot(A(b),prod(a,prod(f,f)))+dot(b,prod(A(a),prod(f,f)))-2*dot(prod(b,f),A(af))
        D=sum(a[i]*b[j]*J[i][j]*(f[i]-f[j])**2 for i in range(n) for j in range(n))
        assert deriv==-D;checks+=1
        V=(dot(prod(a,prod(f,g)),A(b))+dot(prod(b,prod(f,g)),A(a)))/2
        mixed=sum(a[i]*b[j]*J[i][j]*(f[i]-f[j])*(g[i]-g[j]) for i in range(n) for j in range(n))
        skew=sum(a[i]*b[j]*J[i][j]*(f[j]*g[i]-f[i]*g[j]) for i in range(n) for j in range(n))
        assert dot(af,A(bg))==V+(mixed+skew)/2;checks+=1
        Dg=sum(a[i]*b[j]*J[i][j]*(g[i]-g[j])**2 for i in range(n) for j in range(n))
        assert mixed**2<=D*Dg;checks+=1
        # Symmetrize skew to remove its apparent first-order singularity.
        assert 2*skew==sum((a[i]*b[j]-a[j]*b[i])*J[i][j]*(f[j]*g[i]-f[i]*g[j]) for i in range(n) for j in range(n));checks+=1
        assert dot(a,A(b))==dot(b,A(a));checks+=1
    print('PASS',checks,'exact jump-form controls')
    return checks


def dtn():
    checks=0
    for beta in (.5,2.,4.,12.,32.):
        for j in (1,2,4,8,16):
            nu=j+1; s=j*(j+2)
            def y(x,v):
                t=beta*np.exp(-x)
                return float(ive(v,t)/ive(v,beta)*np.exp(t-beta))
            m=lambda v: v+beta*ive(v+1,beta)/ive(v,beta)
            e=m(nu)-m(1)
            val=s*quad(lambda x:y(x,nu)*y(x,1),0,40,epsabs=2e-12)[0]
            assert abs(e-val)<2e-9*max(1.,e),(beta,j,e,val);checks+=1
    print('PASS',checks,'numerical Bessel Wronskian controls')
    return checks


def loop():
    checks=0
    for beta,n in ((1.,10),(4.,18),(12.,30)):
        theta=np.arange(1,n+1)*np.pi/(n+1); weight=2*np.sin(theta)**2/(n+1)
        basis=np.sqrt(weight[:,None])*np.sin(theta[:,None]*np.arange(1,n+1))/np.sin(theta[:,None])
        assert np.max(abs(basis.T@basis-np.eye(n)))<1e-12;checks+=1
        j=np.arange(n); c=ive(j+1,beta)/ive(1,beta); lam=c**4
        A=(basis*(-np.log(lam)))@basis.T
        escore=4*(j+1+beta*ive(j+2,beta)/ive(j+1,beta)-(1+beta*ive(2,beta)/ive(1,beta)))
        E=(basis*escore)@basis.T
        # Literal one-plaquette class-function graph: four electric links and full spatial weight.
        B=1-np.cos(theta); M=np.exp(-beta*B/2)
        C=(basis*lam)@basis.T; K=M[:,None]*C*M[None,:]
        vals,vec=np.linalg.eigh(K); L,l=vals[-1],vals[-2];h,p=vec[:,-1],vec[:,-2]
        if h.sum()<0:h=-h
        r=l/L; v=M*h; w=M*p
        def step(t):
            H=(basis*lam**t)@basis.T
            return H@v,H@w
        def data(t):
            a,af=step(t);b,bg=step(1-t); f=af/a;g=bg/b
            return a,b,f,g
        def N(t):
            a,b,f,g=data(t);return np.dot(a*b,f*f)/L
        def diss(t):
            a,b,f,g=data(t);return -(np.dot(A@b,a*f*f)+np.dot(b,(A@a)*f*f)-2*np.dot(b*f,A@(a*f)))/L
        def mixed(t):
            a,b,f,g=data(t); J=-E.copy();np.fill_diagonal(J,0)
            W=a[:,None]*b[None,:]*J/L;df=f[:,None]-f[None,:];dg=g[:,None]-g[None,:]
            P=(np.dot(a*f*g,E@b)+np.dot(b*f*g,E@a))/(2*L)
            X=np.sum(W*df*dg);S=np.sum(W*(f[None,:]*g[:,None]-f[:,None]*g[None,:]))
            return P,X,S,np.dot(a*f,E@(b*g))/L
        for t,target in ((0.,1.),(.5,r),(1.,r*r)):
            assert abs(N(t)-target)<2e-10;checks+=1
        total=quad(diss,0,1,epsabs=1e-10)[0]
        assert abs(total-(1-r*r))<2e-9;checks+=1
        for t in (.1,.3,.5,.7,.9):
            P,X,S,I=mixed(t);assert abs(I-P-(X+S)/2)<1e-9;checks+=1
        # Full isotropic eigenvalue tangent on the same eigenstates.
        ah,ph=step(.5); potential=np.dot(p*p-h*h,B)
        electric=np.dot(ph,E@ph)/l-np.dot(ah,E@ah)/L
        d=beta*potential-electric
        def gap(b):
            cc=(ive(j+1,b)/ive(1,b))**4; mm=np.exp(-b*B/2); kk=mm[:,None]*((basis*cc)@basis.T)*mm[None,:]
            z=np.linalg.eigvalsh(kk);return np.log(z[-1]/z[-2])
        num=(gap(beta*np.exp(1e-5))-gap(beta*np.exp(-1e-5)))/(2e-5)
        assert abs(d-num)<2e-7;checks+=1
        # Finite character quadrature need not preserve exact positivity of jump kernel.
        print('SU2 loop beta',beta,'rho',r,'integral',total,'isotropic gap tangent',d,'min sampled dissipation',min(diss(t) for t in np.linspace(0,1,21)))
    print('PASS',checks,'finite physical loop bridge/tangent diagnostics')
    return checks

if __name__=='__main__':
    print('TOTAL',rational()+dtn()+loop())
