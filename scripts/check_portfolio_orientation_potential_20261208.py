"""Exact nested orientation Gram potential controls; not a Wilson integral."""
import itertools
import random
import json
import sympy as s


def campaign():
    rng = random.Random(36924)
    counts = dict(pairs=0, determinant=0, schur_order=0, gradient=0,
                  hessian=0, mixed_symmetry=0, scaling=0)
    for trial in range(24):
        n = 4 + trial % 3
        d = 1 + trial % 2
        r = 1 + trial % (n-d)
        Q = s.eye(n)
        for _ in range(3):
            v = s.Matrix([rng.randrange(-3,4) for _ in range(n)])
            if v.dot(v): Q = Q*(s.eye(n)-2*v*v.T/v.dot(v))
        assert Q.T*Q == s.eye(n)
        U, V = Q[:, :d], Q[:, :d+r]
        w = [s.Rational(rng.randrange(1,9),4) for _ in range(n)]
        W = s.diag(*w)
        E = [s.diag(*[int(i == j) for i in range(n)]) for j in range(n)]
        g, h = U.T*W*U, V.T*W*V
        K = h[d:, d:]-h[d:, :d]*g.inv()*h[:d, d:]
        assert h.det() == g.det()*K.det()
        counts['determinant'] += 1
        for X in (K-min(w)*s.eye(r), max(w)*s.eye(r)-K):
            for m in range(1,r+1):
                for ix in itertools.combinations(range(r),m):
                    assert X.extract(ix,ix).det() >= 0
                    counts['schur_order'] += 1
        P, R = U*g.inv()*U.T*W, V*h.inv()*V.T*W
        assert (R-P)*(R-P) == R-P and s.trace(R-P) == r
        counts['pairs'] += 1
        G = []
        J = s.zeros(n)
        for i in range(n):
            a, b = U.T*W*E[i]*U, V.T*W*E[i]*V
            v = s.trace(h.inv()*b)-s.trace(g.inv()*a)
            assert v == s.trace(E[i]*(R-P))
            G.append(v); counts['gradient'] += 1
            for j in range(n):
                c, e = U.T*W*E[j]*U, V.T*W*E[j]*V
                # Derivative in log weight j of log-Gram gradient i.
                f = int(i==j)*v-s.trace(h.inv()*e*h.inv()*b)+s.trace(g.inv()*c*g.inv()*a)
                assert f == int(i==j)*s.trace(E[i]*(R-P))-s.trace(E[i]*R*E[j]*R)+s.trace(E[i]*P*E[j]*P)
                J[i,j] = f; counts['hessian'] += 1
        assert J == J.T and J*s.ones(n,1) == s.zeros(n,1)
        assert sum(G) == r
        counts['mixed_symmetry'] += 1
        t = s.Rational(7,3)
        assert (t*h).det()/(t*g).det() == t**r*h.det()/g.det()
        counts['scaling'] += 1
    return counts

if __name__ == '__main__':
    print(json.dumps(campaign(),sort_keys=True))
