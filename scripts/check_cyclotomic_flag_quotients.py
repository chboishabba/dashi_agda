"""Exact rational Gram certificates on public synthetic cyclotomic lattices.
A supplied unimodular flag is required; this is not a discovery/sampling oracle.
Classical Schur complements, slope filtration, and Anthropic P01 Theorem 10.1.
"""
import random
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form


def integral(A):
    return all(x.is_Integer is True for x in A)


def positive(A):
    return A == A.T and all(A[:j, :j].det() > 0 for j in range(1, A.rows + 1))


def shift(n):
    Z = s.zeros(n)
    for j in range(n):
        Z[(j + 1) % n, j] = -1 if j == n - 1 else 1
    return Z


def certificate(G, Z, U, n):
    """Returns canonical stage HNFs for an admitted rank-one-module flag.
    Equal successive quotient slopes are grouped; declining slopes refuse.
    """
    r = G.rows
    if not (isinstance(n, int) and n > 0 and n & (n - 1) == 0
            and r > 0 and r % n == 0 and G.shape == Z.shape == U.shape == (r, r)
            and all(x.is_Rational is True for x in G) and integral(Z)
            and integral(U) and abs(U.det()) == 1 and positive(G)
            and Z.T * G * Z == G and Z**n == -s.eye(r)):
        return None
    H, A = U.T * G * U, U.inv() * Z * U
    if any(A[i:, :i] != s.zeros(r-i, i) for i in range(n, r, n)):
        return None
    determinants, quotient_grams, stages = [], [], [s.zeros(r, 0)]
    for i in range(0, r, n):
        j = i + n
        Q = H[i:j, i:j]
        if i:
            Q -= H[i:j, :i] * H[:i, :i].inv() * H[:i, i:j]
        d = Q.det()
        if not positive(Q) or A[i:j, i:j].T * Q * A[i:j, i:j] != Q:
            return None
        if determinants and d < determinants[-1]:
            return None
        if i and d == determinants[-1]:
            stages[-1] = hermite_normal_form(U[:, :j])
        else:
            stages.append(hermite_normal_form(U[:, :j]))
        determinants.append(d)
        quotient_grams.append(Q)
    return determinants, quotient_grams, stages


def campaign():
    rng = random.Random(369)
    fixtures = assertions = 0
    def check(value):
        nonlocal assertions
        assert value
        assertions += 1
    for n in (1, 2, 4, 8):
        for k in (2, 3):
            for case in range(4):
                r = n*k
                weights = sorted(rng.randrange(1, 5) for _ in range(k))
                # Rational triangular shear: real orthogonal projection is
                # available, but not necessarily an integral direct splitting.
                T = s.eye(k)
                for i in range(k):
                    for j in range(i+1,k):
                        T[i,j] = s.Rational(rng.randrange(-3,4), 2)
                D = s.diag(*weights)
                F = s.kronecker_product(T,s.eye(n))
                G0 = F.T*s.kronecker_product(D,s.eye(n))*F
                Z0 = s.diag(*([shift(n)]*k))
                B = s.eye(r)
                for _ in range(5):
                    i,j = rng.sample(range(r),2)
                    B[:,j] += rng.choice((-2,-1,1,2))*B[:,i]
                U = B.inv()
                G,Z = B.T*G0*B,U*Z0*B
                result = certificate(G,Z,U,n)
                check(result is not None)
                ds,qs,stages = result
                check(ds == [s.Integer(w)**n for w in weights])
                check(qs == [w*s.eye(n) for w in weights])
                check(s.prod(ds) == G.det())
                check([x.cols for x in stages] == [0]+[n*(i+1) for i,w in enumerate(weights) if i==k-1 or weights[i+1]!=w])
                for H in stages:
                    if H.cols:
                        check(hermite_normal_form(H.row_join(Z*H)) == H)
                check(certificate(G,Z,s.diag(*([2]+[1]*(r-1)))*U,n) is None)
                badZ = Z.copy(); badZ[0,0] += 1
                check(certificate(G,badZ,U,n) is None)
                fixtures += 1
        # Exact nonintegrally split example: weights 4, 9; shear 1/2.
        I=s.eye(n); G=s.kronecker_product(s.Matrix([[4,2],[2,10]]),I)
        Z=s.diag(shift(n),shift(n))
        ds,qs,stages=certificate(G,Z,s.eye(2*n),n)
        check(ds == [4**n,9**n])
        check(qs == [4*I,9*I])
        check([x.cols for x in stages]==[0,n,2*n])
        # Orthogonal lift of the quotient generators has half-integral coordinates.
        check(-G[:n,:n].inv()*G[:n,n:] == -I/2)
        # A reversed slope flag and a non-invariant flag must refuse.
        Gbad=s.diag(9*I,4*I)
        check(certificate(Gbad,Z,s.eye(2*n),n) is None)
        if n>1:
            U=s.eye(2*n); U.col_swap(0,n)
            check(certificate(s.eye(2*n),Z,U,n) is None)
    print(f'PASS {fixtures} randomized public flags, {assertions} exact checks; degrees 1,2,4,8; no hidden-flag discovery')

if __name__=='__main__':
    campaign()
