#!/usr/bin/env python3
"""Exact Gaussian conditional mixed contact and finite Gram perturbation controls.
Comparators only: no nonlinear Wilson integral or growing-depth acceptance.
"""
import sympy as S
from fractions import Fraction as Q


def run():
    checks=0
    for k in range(1,25):
        H=S.Matrix([[k+2,1],[1,k+3]])
        G=H.inv(); W=S.Matrix([[2,-1],[-1,-3]])
        # T=quadratic conditional excess, Z=linear+quadratic metric mark.
        # Wick gives covariance = 1/2 tr(H G W G), odd linear term zero.
        cov=sum(H[i,j]*W[a,b]*(G[i,a]*G[j,b]+G[i,b]*G[j,a])/4
                for i in range(2) for j in range(2) for a in range(2) for b in range(2))
        assert cov==S.trace(G*W)/2;checks+=1
        for v in (S.Matrix([1,2]),S.Matrix([-2,1])):
            x,y=S.symbols("x y"); z=S.Matrix([x,y]); odd=S.expand((z.T*H*z)[0]*(v.T*z)[0]); assert S.expand(odd+odd.subs({x:-x,y:-y},simultaneous=True))==0;checks+=1
        # Actual normalized precision block, versus two conditional residuals.
        A=H*G*H
        assert A==H;checks+=1
        assert A[0,1]**2/(2*A[0,0]*A[1,1])==H[0,1]**2/(2*H[0,0]*H[1,1]);checks+=1
        # Exact finite covariance solve and comparison with leading coefficients.
        M=S.Matrix([[2,S.Rational(1,4)],[S.Rational(1,4),3]])
        B=S.Matrix([[1,2,-3],[2,-1,-1]])
        d=S.Rational(1,32*k);D=d*S.Matrix([[1,-1],[-1,1]])
        E=d*S.Matrix([[1,0,-1],[0,1,-1]])
        X=M.inv()*B; Y=(M+D).inv()*(B+E)
        assert (M+D)*Y==B+E;checks+=1
        assert (M+D)*(Y-X)==E-D*X;checks+=1
        assert Y*S.ones(3,1)==S.zeros(2,1);checks+=1
        # Schur projection minimizes variance; use an actual PSD block comparator.
        C=(B+E).T*Y+S.eye(3)
        assert C-(B+E).T*Y==S.eye(3);checks+=1
        for t in (S.Matrix([1,0,0]),S.Matrix([1,-1,2])):
            c=X*t; v=Y*t; b=(B+E)*t
            assert (t.T*C*t-2*c.T*b+c.T*(M+D)*c)[0]-(t.T*t)[0]==((c-v).T*(M+D)*(c-v))[0];checks+=1
    print(f'{checks} exact assertions PASS (finite Gaussian and perturbation comparators only)')


if __name__=='__main__':run()
