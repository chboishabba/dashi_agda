"""Exact reciprocal Maxwell/material core energy identity from original geometry.

Tests the UNROUNDED global block on the full normalized Whitney geometry.
Does not assert positivity for the delayed/active/controller remainder.
"""
import sympy as S
from solar_steelman_history_coefficient_partition import piece

def verify(m,a,lo=S.Integer(0),hi=S.Rational(1,100),degree=4):
    (A,ea),_,_,_=piece(m,a,lo,hi,degree,cell=-1)
    d=m['d'];M,N,H=d['M'],d['N'],m['H']
    n=M.rows+N.rows+H.rows
    core=A[:n,:n]
    P=S.diag(M,N,2*H)
    residual=P*core+core.T*P
    if residual!=S.zeros(n):raise AssertionError('Maxwell/material core skew mismatch')
    assert all(v.is_Rational for v in core.values())
    return dict(dim=n,core_skew=True,poly_error=ea)

def fixture():
    M=S.eye(1);N=S.eye(1);H=S.eye(1)
    # Exact 3D hand-checked port Hamiltonian core; synthetic negative control.
    C=S.Matrix([[1]]);B=S.Matrix([[2]])
    A=S.Matrix([[0,1,-2],[-1,0,0],[1,0,0]])
    P=S.diag(M,N,2*H)
    assert P*A+A.T*P==S.zeros(3)
    bad=A.copy();bad[0,2]+=1
    assert P*bad+bad.T*P!=S.zeros(3)
    print('PASS exact three-state core skew and perturbed negative control')

if __name__=='__main__':fixture()
