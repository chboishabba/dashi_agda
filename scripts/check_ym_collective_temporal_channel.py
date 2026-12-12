#!/usr/bin/env python3
"""Exact finite positive-transfer comparators, not continuous Wilson or Clay.
Construct K=M C M with product temporal factor C and nonproduct u=M h.
The ground-state transform is rational even when M,h are not.
"""
from itertools import product, combinations
import sympy as S


def psd(A):
    assert A == A.T
    count=0
    for k in range(1,A.rows+1):
        for ix in combinations(range(A.rows),k):
            assert A.extract(ix,ix).det() >= 0
            count+=1
    return count


def conditional_projection(weights, labels):
    n=len(weights)
    E=S.zeros(n)
    groups={}
    for i,label in enumerate(labels): groups.setdefault(label,[]).append(i)
    for ids in groups.values():
        z=sum(weights[i] for i in ids)
        for i,j in product(ids,repeat=2): E[i,j]=weights[j]/z
    return E


def run():
    count=0
    states=list(product((0,1),repeat=2)); n=len(states); I=S.eye(n)
    # Unequal stationary weights and nonproduct temporal-output laws.
    for vals in ((1,1,1,1),(1,2,3,7),(7,1,1,7),(1,5,2,3)):
        u=S.Matrix(vals)
        C=S.Matrix([[S.Integer(3)**sum(a==b for a,b in zip(x,y)) for y in states] for x in states])
        cu=C*u
        pi=[u[i]*cu[i]/(u.dot(cu)) for i in range(n)]
        W=S.diag(*pi)
        P=S.Matrix([[C[i,j]*u[j]/cu[i] for j in range(n)] for i in range(n)])
        assert W*P==P.T*W;count+=1
        count+=psd(W*P)+psd(W*(I-P))
        H=conditional_projection(pi,[0]*n); Q=I-H
        E=[conditional_projection(pi,[x[1-i] for x in states]) for i in range(2)]
        # Exact conservative A= max pi/product-uniform ratio / min ratio.
        A=max(pi)/min(pi)
        count+=psd(W*(A*sum((I-e for e in E),S.zeros(n))-Q))
        # Output Bessel constant 2 is universal for two subspaces. Use the
        # actual single-coordinate rectangular bound 9, giving q=1/2.
        B=S.Integer(2); q=S.Rational(1,2); D=q*q/(1-q*q)
        Vs=[S.zeros(n) for _ in range(2)]; noise=S.zeros(n)
        for x in range(n):
            wx=list(P.row(x)); Wx=S.diag(*wx); J=conditional_projection(wx,[0]*n)
            projs=[conditional_projection(wx,[y[i] for y in states])-J for i in range(2)]
            for i,R in enumerate(projs): Vs[i]+=pi[x]*Wx*R
            noise+=pi[x]*Wx*(I-J)
            count+=psd(Wx*(B*(I-J)-sum(projs,S.zeros(n))))
        assert noise==W*(I-P*P);count+=1
        for i,e in enumerate(E):
            count+=psd(D*Vs[i]-P.T*W*(I-e)*P)
        count+=psd(A*B*D*noise-P.T*W*Q*P)
        # Algebraic conversion ||Q P r||^2 <= A B D (||r||²-||P r||²)
        # to simpler rational compression floor 1/[2(1+A B D)].
        c=1/(2*(1+A*B*D))
        count+=psd(W*(I-P-c*Q))
        for b in (1,2,4,8):
            cb=b*c/(1+(b-1)*c)
            count+=psd(W*(I-P**b-cb*Q))
    print('PASS',count,'exact assertions; finite two-coordinate comparators only')
    return count

if __name__=='__main__':run()
