#!/usr/bin/env python3
"""Exact noncommutative SU2 fundamental/adjoint/reducible Casimir source controls."""
from itertools import product
import sympy as S

I=S.I
fund=[I*S.Matrix([[0,1],[1,0]]),I*S.Matrix([[0,-I],[I,0]]),I*S.diag(1,-1)]
eye=S.eye(3)
adj=[-2*S.Matrix.hstack(*(eye[:,i].cross(eye[:,j]) for j in range(3))) for i in range(3)]
checks=0
def ck(x):
    global checks
    assert x
    checks+=1

def run(L):
    n=L[0].rows;C=-sum((a*a for a in L),S.zeros(n));CA=8
    for a in L:
        ck(C*a==a*C);ck(sum((b*(b*a-a*b)-(b*a-a*b)*b for b in L),S.zeros(n))==-CA*a)
    for coeff in product(range(-1,2),repeat=3):
        if not any(coeff):continue
        X=sum((a*v for a,v in zip(L,coeff)),S.zeros(n));m=S.simplify(-S.trace(X*X))
        c1=S.simplify(-S.trace(C*X*X)/m);c2=S.simplify(-S.trace(C*C*X*X)/m)
        ck(c2>=c1*c1)
        T=sum((4*X*X*a*a+2*X*a*X*a for a in L),S.zeros(n))
        ck(S.simplify(S.trace(T)-S.trace((CA*S.eye(n)-6*C)*X*X))==0)
        ck(S.simplify(S.trace(C*T)-S.trace((CA*C-6*C*C)*X*X))==0)
        for l,w in product((S.Rational(-1,20),0,S.Rational(1,10)),(-1,0,1)):
            H=S.eye(n)+l*w*C;h=1+l*w*c1;ck(h>0)
            left=-S.trace(H*T)/(m*h)
            right=CA-6*c1-6*l*w*(c2-c1*c1)/h
            ck(S.simplify(left-right)==0)
    return c1,c2

if __name__=='__main__':
    assert run(fund)==(3,9)
    assert run(adj)==(8,64)
    assert run([S.diag(a,b) for a,b in zip(fund,adj)])==(7,53)
    print(checks,'exact noncommutative Casimir source assertions PASS')
