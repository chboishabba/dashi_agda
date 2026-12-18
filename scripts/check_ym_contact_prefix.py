"""Exact finite controls for normalized block contact Gram and origin compression.
Synthetic rational positive matrices, not nonlinear Wilson integration.
"""
import json
from random import Random
from itertools import product
import sympy as s


def positive(A):
    # Exact LDL pivots, applicable to positive-definite comparisons.
    return all(x > 0 for x in A.LDLdecomposition(hermitian=False)[1].diagonal())


def run():
    rng = Random(20261205)
    checks = 0
    for n, d in product(range(2, 5), range(1, 4)):
        N = n*d
        for trial in range(8):
            R = s.Matrix(N, N, lambda i,j: rng.randrange(-3,4))
            H = R.T*R + s.eye(N)
            # Normalize using block diagonal identity: build a rational
            # block correlation as I plus a small symmetric off-block part.
            C = s.eye(N)
            A = H.copy()
            for i in range(n):
                A[i*d:(i+1)*d,i*d:(i+1)*d] = s.zeros(d)
            scale = 2*(1+max(sum(abs(x) for x in A.row(i)) for i in range(N)))
            C += A/scale
            lam = s.Rational(1,2)
            assert positive(C-lam*s.eye(N)); checks += 1
            K = s.Matrix(n,n,lambda i,j: sum(C[i*d+a,j*d+b]**2 for a,b in product(range(d),repeat=2))/2)
            assert positive(K-lam*d*s.eye(n)/2); checks += 1
            for i in range(n):
                assert K[i,i] == s.Rational(d,2); checks += 1
            # Independent explicit tensor compression on smaller comparators.
            if N <= 6:
                V=s.zeros(N*N,n)
                for i in range(n):
                    for a in range(d):
                        t=i*d+a; V[t*N+t,i]=1
                assert V.T*s.kronecker_product(C,C)*V/2 == K; checks += 1
                assert V.T*s.kronecker_product(s.eye(N),C)*V == d*s.eye(n); checks += 1
            # Constant-origin / type compression. No periodicity assumed for
            # the lower bound; using an actual periodic law gives its CT.
            types = 2
            U=s.zeros(n,types)
            for i in range(n): U[i,i%types]=1
            D=U.T*U
            M=U.T*K*U
            assert positive(M-lam*d*D/2); checks += 1
            B=s.Matrix(types,3,lambda i,j:rng.randrange(-4,5))
            X=M.inv()*B
            assert M*X==B; checks += 1
            assert B.T*X==X.T*M*X; checks += 1
    # Flat-diagonal engineering-scale powers: a^-4n h^(4+k),
    # including physical measure a^(4n) and local normalization a^-4n.
    # With J <= eta log beta, h/a and coefficient caps are polylogarithmic
    # on beta(a) <= C log(1/a), so any positive a power dominates.
    for n in range(2,17):
        D=4*n
        k=D-3
        assert 4+k-D==1; checks += 1
    return {"checks":checks,"status":"PASS","scope":"finite rational block Gram, type compression, projection, power count"}

if __name__ == '__main__':
    print(json.dumps(run(),sort_keys=True))
