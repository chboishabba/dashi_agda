#!/usr/bin/env python3
"""Exact finite comparator for the physical slab conditional-variance proof.
Q8 on a spatial cycle with temporal plaquettes only (no spatial plaquettes).
Not a continuous-group, 4D, or physical cutoff-uniform gap certificate.
"""
from itertools import combinations
import sympy as S
from check_ym_terminal_slab_curvature import G,word,inv,conv,w


def psd(A):
    assert A==A.T
    n=A.rows; count=0
    for k in range(1,n+1):
        for ids in combinations(range(n),k):
            assert A.extract(ids,ids).det()>=0
            count+=1
    return count


def run():
    # Exact gauge-integrated temporal slab; original cycle donor verifies
    # this convolution against all 8^4 temporal gauge-link sums.
    a={x:w(x) for x in G};a4=conv(conv(a,a),conv(a,a))
    K=S.Matrix([[sum(a4[word(x,g,inv(y),inv(g))] for g in G) for y in G] for x in G])
    n=len(G);one=S.ones(n,1);I=S.eye(n);J=one*one.T/n
    row=sum(K.row(0));assert K*one==row*one and min(K)>0
    T=K/row;assert T==T.T
    count=psd(T)
    # The actual gauge-invariant retained readout is center membership of
    # the spatial cycle holonomy. Exact stationary law is uniform on G.
    classes=[[i for i,x in enumerate(G) if abs(x)==1],
             [i for i,x in enumerate(G) if abs(x)!=1]]
    P=S.zeros(n)
    for c in classes:
        for i in c:
            for j in c:P[i,j]=S.Rational(1,len(c))
    assert P==P.T and P*P==P and P*J==J
    D=(I-T)/n; R=(I-P)/n; C=(P-J)/n
    v=S.Matrix([1 if abs(x)==1 else -S.Rational(1,3) for x in G])
    delta=(v.T*D*v)[0]/(v.T*v)[0]*n
    assert 0<delta<=1 and P*D*P==delta*C
    # Posterior X | C(X)=c,Y=y is T[x,y]/sum_{i in c}T[i,y].
    kappa=min(len(c)*T[x,y]/sum(T[i,y] for i in c)
              for c in classes for x in c for y in range(n))
    assert 0<kappa<=1
    V=I/n
    for c in classes:
        for y in range(n):
            u=S.Matrix([T[i,y] if i in c else 0 for i in range(n)])
            V-=u*u.T/(n*sum(u))
    # E Var(f(X)|C(X),Y)=f^T V f, actual residual variance=f^T R f.
    count+=psd(V-kappa*R)
    count+=psd(2*D-V)
    # Coarse compression and the full claimed Dirichlet lower floor.
    gamma=kappa*delta/(2*kappa+2*delta+4)
    count+=psd(D-gamma*(I-J)/n)
    assert V*one==S.zeros(n,1)
    print('actual cycle posterior kappa',kappa,'retained delta',delta,'full floor gamma',gamma,flush=True)
    print('PASS',count,'exact principal minors; finite Q8 comparator only',flush=True)
    return count

if __name__=='__main__':run()
