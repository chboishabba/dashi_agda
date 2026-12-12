#!/usr/bin/env python3
"""Exact rational finite operator fixtures for P.95/P.408 neutral return.
Not a Wilson transfer construction or proof of its gap.
"""
import sympy as S
from itertools import product
Q=S.Rational
checks=0

def ck(x):
    global checks
    assert bool(x)
    checks+=1

def psd(A):
    from itertools import combinations
    return all(A.extract(I,I).det()>=0 for k in range(1,A.rows+1) for I in combinations(range(A.rows),k))

I=S.eye(2)
for d1,d2,a1,a2,u,v in product([Q(0),Q(1,4),Q(1,2)],[Q(1,4),Q(1,2)],[Q(1,4),Q(1,2)],[Q(1,4),Q(1,2)],[Q(-1,8),Q(0),Q(1,8)],[Q(-1,8),Q(0),Q(1,8)]):
    D=S.diag(d1,d2); A=S.diag(a1,a2); B=S.Matrix([[u,v],[v,-u]])
    T=A.row_join(B.T).col_join(B.row_join(D))
    if not psd(T) or not psd(S.eye(4)-T): continue
    r=max(d1,d2)
    for q in [Q(3,4),Q(7,8),Q(1)]:
        C=q*I-D; inv=C.inv(); exact=B.T*inv*B; schur=q*I-A-exact
        ck(psd(q*S.eye(4)-T)==psd(schur))
        for k in range(4):
            head=sum((B.T*D**j*B/q**(j+1) for j in range(k)),S.zeros(2))
            tail=exact-head
            ck(tail==B.T*D**k*inv*B/q**k)
            ck(psd(tail))
            ck(psd(B.T*D**k*B/(q**k*(q-r))-tail))
        S1=I-A-B.T*(I-D).inv()*B
        ck(schur==S1-(1-q)*(I+B.T*inv*(I-D).inv()*B))
        ck(psd(S1))
# Cross feedback norm bound overestimates actual orthogonal return directions.
# A=diag(3/4,1/4), D=1/2, B=(0,1/4), actual T<=3/4; scalar majorant fails strict at q=3/4.
A=S.diag(Q(3,4),Q(1,4)); D=S.Matrix([[Q(1,2)]]); B=S.Matrix([[0,Q(1,4)]])
T=A.row_join(B.T).col_join(B.row_join(D)); q=Q(4,5)
ck(psd(T)); ck(psd(q*S.eye(3)-T)); ck((q-Q(3,4))*(q-Q(1,2)) < Q(1,4)**2)
# A static neutral mode is not made contracting by positive-return elimination.
A=S.Matrix([[1]]); D=S.Matrix([[Q(1,2)]]); B=S.Matrix([[0]])
ck((I[:1,:1]-A-B.T*(S.eye(1)-D).inv()*B)==S.zeros(1))
print(f'PASS {checks} exact rational assertions')
