#!/usr/bin/env python3
"""Exact algebra controls for radial source and amplitude-vs-momentum Schur jets.
No continuous Wilson integration or uniform-in-depth estimate.
"""
import sympy as S
from fractions import Fraction as Q
import json, sys

def contact(path):
    a=json.load(open(path));X=[[Q(x) for x in r] for r in a['subtraction']];B=[[Q(x) for x in r] for r in a['mixed_gram']];D=[[Q(x) for x in r] for r in a['removed_gram']];n=0
    for i in range(45):
        for A in (X,B):
            assert sum(A[i][j] for j in (1,5,8,10))==0;n+=1
    for j in range(11):
        for k in range(11):
            assert sum(B[i][j]*X[i][k] for i in range(45))==D[j][k];n+=1
            assert D[j][k]==D[k][j];n+=1
    print('actual contact checks',n,'column norms',[str(sum(abs(r[j]) for r in X)) for j in range(11)])

def run():
    x,y,g,s,p=S.symbols('x y g s p',real=True);z=S.Matrix([x,y]);n=0
    for k in range(1,9):
        H=S.Matrix([[k+2,1],[1,k+3]])
        E=(z.T*H*z)[0]/2+x*x*y/3+(x*x+y*y)**2/5
        loga=x/7+y*y/11
        # On the regular patch, V=z/2. The difference W-(E/g^2-d/2)
        # is the cubic/higher Euler defect plus the amplitude derivative.
        W=sum(z[i]*S.diff(E/g**2-loga,z[i]) for i in range(2))/2-1
        defect=S.expand((W-E/g**2+1).subs({x:g*x,y:g*y},simultaneous=True))
        assert S.expand(defect).coeff(g,0)==0;n+=1
        assert S.expand(defect).coeff(g,1)==x*x*y/6-x/14;n+=1
        # A smooth vector field vanishing at the flat point preserves the
        # second-order vanishing ideal, including under repeated derivatives.
        V=S.Matrix([x+y+x*y,2*y-x+x*x]);F=E
        for j in range(5):
            assert F.subs({x:0,y:0})==0;n+=1
            assert all(S.diff(F,v).subs({x:0,y:0})==0 for v in z);n+=1
            F=S.expand(sum(V[i]*S.diff(F,z[i]) for i in range(2)))
        # Mixed cubic Hessian from actual curvature chain rule on a finite
        # polynomial comparator: A^T F_qv + L_q^T C + L_v^T F_q.
        u,v,q=S.symbols('u v q');F=S.Matrix([u+2*v+q+u*v+q*v,2*u-v+3*q+u*q+v*q,u-v+q+u*v]);origin={u:0,v:0,q:0}
        at=lambda M:M.subs(origin)
        K=at(S.diff((F.T*F)[0]/2,u,v,q));rhs=(at(F.diff(u)).T*at(F.diff(q,v))+at(F.diff(q,u)).T*at(F.diff(v))+at(F.diff(v,u)).T*at(F.diff(q)))[0]
        assert K==rhs;n+=1
        # Background amplitude s is independent of external momentum p.
        A=S.Integer(k+2)+p/3;D=S.Integer(k+3)+p/5;K=1+p+p*p/7
        schur=D+s*s/11-s*s*K*K/A
        assert S.simplify(S.diff(schur,s,2).subs(s,0)/2-(S.Rational(1,11)-K*K/A))==0;n+=1
        # PSD debt does not imply its p^2 coefficient has a fixed sign.
        assert S.expand((1-p*p)**2).coeff(p,2)==-2;n+=1
        assert S.expand((1+p*p)**2).coeff(p,2)==2;n+=1
    print('PASS',n,'exact radial, vanishing-ideal and mixed-shell algebra assertions')
if __name__=='__main__':
    run()
    if len(sys.argv)>1:contact(sys.argv[1])
