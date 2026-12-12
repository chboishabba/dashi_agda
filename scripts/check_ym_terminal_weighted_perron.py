#!/usr/bin/env python3
"""Exact Perron reuse: weighted half-cylinder barriers and ground-state form.
Finite rational comparators only, not original continuous weak-coupling rows.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as S

def test_barriers():
    # Two spatial types, row sums of M can exceed one, but Mw <= q w.
    A=S.Matrix([[Q(1,10),Q(3,4)],[Q(1,100),Q(1,10)]])
    D=S.Matrix([[Q(1,20),Q(1,2)],[Q(1,100),Q(1,20)]])
    w=S.Matrix([4,1]); q=Q(3,4); M=A+2*D
    assert max(sum(M.row(i)) for i in range(2))>1
    assert all(a<=b for a,b in zip(M*w,q*w))
    count=2
    for n in range(1,17):
        C=S.zeros(2*n); b=S.zeros(2*n,1)
        for t in range(n):
            C[2*t:2*t+2,2*t:2*t+2]=A
            if t:C[2*t:2*t+2,2*t-2:2*t]=D
            if t+1<n:C[2*t:2*t+2,2*t+2:2*t+4]=D
        b[:2,0]=D*w
        W=S.Matrix([q**(t+1)*wi for t in range(n) for wi in w])
        assert all(x<=y for x,y in zip(C*W+b,W));count+=2*n
        u=(S.eye(2*n)-C).inv(method='DM')*b
        assert all(0<=x<=y for x,y in zip(u,W));count+=2*n
        z=S.zeros(2*n,1)
        for _ in range(8):
            z=b+C*z
            assert all(0<=x<=y for x,y in zip(z,W));count+=2*n
    print('weighted layer barrier checks',count,'unweighted row max',max(sum(M.row(i)) for i in range(2)))
    return count

def quotient():
    # Translation invariant two-type torus: repeated type weights, exact
    # quotient row sums. Compare quotient spectrum with all finite momenta
    # via positive lifted eigenvector (not a numerical spectral assertion).
    Qm=S.Matrix([[Q(1,4),1],[Q(1,16),Q(1,4)]])
    w=S.Matrix([4,1]); assert Qm*w==w/2; count=1
    for n in range(2,17):
        M=S.zeros(2*n)
        for i in range(n):
            M[2*i:2*i+2,2*i:2*i+2]+=Qm/2
            M[2*i:2*i+2,2*((i+1)%n):2*((i+1)%n)+2]+=Qm/2
        v=S.Matrix(list(w)*n)
        assert M*v==v/2;count+=2*n
        for i in range(n):
            for j,k in product(range(2),repeat=2):
                assert sum(M[2*i+j,2*t+k] for t in range(n))==Qm[j,k];count+=1
    print('translation/type quotient checks',count)
    return count

def ground_state():
    # Positive reversible two-state comparator with nonconstant rational h.
    # K h=h, K symmetric PSD, eigs 1,1/2. No Wilson physical promotion.
    h=S.Matrix([1,2]); K=S.eye(2)/2+h*h.T/10
    assert K*h==h;assert K.det()==Q(1,2);count=2
    for u in product(range(-4,5),repeat=2):
        f=S.diag(*list(h))*S.Matrix(u)
        e=(f.T*(S.eye(2)-K)*f)[0]
        edge=sum(K[i,j]*h[i]*h[j]*(u[i]-u[j])**2/2 for i,j in product(range(2),repeat=2))
        var=sum(h[i]**2*u[i]**2 for i in range(2))-sum(h[i]**2*u[i] for i in range(2))**2/5
        assert e==edge; assert e==var/2;count+=2
    print('ground-state Dirichlet exact checks',count)
    return count

if __name__=='__main__':
    print('PASS',test_barriers()+quotient()+ground_state(),'exact checks; no physical Wilson row certificate')
