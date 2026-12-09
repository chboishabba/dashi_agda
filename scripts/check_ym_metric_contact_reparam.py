#!/usr/bin/env python3
"""Exact finite Gaussian checks of the source reparametrization/contact identity.
These are not compact-group Poisson solves or Wilson integration.
"""
import sympy as S
from random import Random

def sym(a):return (a+a.T)/2

def run():
    rng=Random(20261205);checks=0
    for trial in range(96):
        n=4
        def rand():return S.Matrix(n,n,lambda i,j:rng.randrange(-3,4))
        R=rand();H=R.T*R+S.eye(n);C=H.inv()
        # Forms are x.T A x + c; W_V=V S-div V for S=x.T H x/2.
        def W(V):return (sym(H*V),-S.trace(V))
        def E(a):return S.trace(a[0]*C)+a[1]
        def cov(a,b):return 2*S.trace(a[0]*C*b[0]*C)
        def add(a,b):return(a[0]+b[0],a[1]+b[1])
        def scale(a,s):return(a[0]*s,a[1]*s)
        def D(V,a):return (V.T*a[0]+a[0]*V,S.Integer(0))
        Vs=[];xis=[]
        for r in range(n):
            V=S.zeros(n);V[r,:]=H[r,:]/(2*H[r,r]);Vs.append(V)
            xi=(H[:,r]*H[r,:]/(2*H[r,r]),-S.Rational(1,2));xis.append(xi)
            assert W(V)==xi and E(xi)==0;checks+=2
        for r in range(n):
            for s in range(n):
                assert cov(xis[r],xis[s])==H[r,s]**2/(2*H[r,r]*H[s,s]);checks+=1
        # Contact subtraction coefficients are arbitrary linear combinations
        # of the true conditional score innovations, with overlapping supports.
        V=-sum((rng.randrange(-2,3)*v for v in Vs),S.zeros(n))
        U=-sum((rng.randrange(-2,3)*v for v in Vs),S.zeros(n))
        M=(sym(rand()),S.Integer(1));K=(sym(rand()),S.Integer(-1));N=(sym(rand()),S.Integer(2));O=(sym(rand()),S.Integer(0))
        wv,wu=W(V),W(U)
        assert E(wv)==0 and E(wu)==0;checks+=2
        assert cov(wv,O)==E(D(V,O)) and cov(wu,O)==E(D(U,O));checks+=2
        Ms,Ks=add(M,wv),add(K,wu)
        Ns=add(N,add(add(D(V,K),D(U,M)),scale(add(D(V,wu),D(U,wv)),S.Rational(1,2))))
        assert E(Ms)==E(M) and E(Ks)==E(K);checks+=2
        assert cov(Ms,Ks)-E(Ns)==cov(M,K)-E(N);checks+=1
        assert E(D(V,O))-cov(O,Ms)==-cov(O,M);checks+=1
        # Independent coordinate differentiation of exp(tV+sU) through ts.
        mixed=(V*U+U*V)/2
        actual=sym(mixed.T*H+H*mixed+V.T*H*U+U.T*H*V)/2
        assert actual==scale(add(D(V,wu),D(U,wv)),S.Rational(1,2))[0];checks+=1
    print(f'{checks} exact assertions PASS (96 rational Gaussian source reparametrizations)')
if __name__=='__main__':run()
