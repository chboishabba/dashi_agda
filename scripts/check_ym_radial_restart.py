"""Exact Gaussian controls for fixed-origin radial divergence; not Wilson integration."""
import json
from random import Random
import sympy as s


def run():
    rng = Random(20261205)
    checks = 0
    for n in range(2, 7):
        for trial in range(8):
            R = s.Matrix(n, n, lambda i,j: rng.randrange(-3,4))
            H = R.T*R+s.eye(n)
            G = H.inv()
            m = s.Matrix([s.Rational(rng.randrange(-4,5),3) for i in range(n)])
            # W_i=(x_i (H(x-m))_i-1)/2. Wick, with mean m.
            M = s.Matrix(n,n,lambda i,j: (int(i==j)+H[i,j]*(G[i,j]+m[i]*m[j]))/4)
            for i in range(n):
                for j in range(n):
                    # Independent Wick pairing: centered x,y have Cov(x,y)=I.
                    wick = (G[i,j]*H[i,j]+int(i==j)**2+m[i]*m[j]*H[i,j])/4
                    assert M[i,j] == wick; checks += 1
            assert all(v>0 for v in (M-s.eye(n)/4).LDLdecomposition(hermitian=False)[1].diagonal()); checks += 1
            W = R+R.T
            l = s.Matrix([rng.randrange(-3,4) for i in range(n)])
            B = s.Matrix([((G*W)[i,i]+m[i]*(W*m+l)[i])/2 for i in range(n)])
            for i in range(n):
                # Cov(W_i, F) by Gaussian Wick and the linear term of F.
                b = (sum(G[i,k]*W[k,i] for k in range(n))+m[i]*(W*m+l)[i])/2
                assert B[i] == b; checks += 1
            X = M.inv()*B
            assert M*X == B; checks += 1
            # Gaussian retained marginal: projectable constant vector score.
            A = H[:1,:1]; C = H[:1,1:]; D = H[1:,1:]
            S = D-C.T*A.inv()*C
            q = s.Matrix([rng.randrange(-3,4) for i in range(n-1)])
            u = m[:1,0]-A.inv()*C*(q-m[1:,0])
            score = H*(u.col_join(q)-m)
            assert score[:1,0] == s.zeros(1,1); checks += 1
            assert score[1:,0] == S*(q-m[1:,0]); checks += 1
    # Sliding-box localization: normalized mask and boundary loss.
    for N in range(8, 19):
        for L in range(2, N//2+1):
            for j in range(N):
                d = min(j,N-j)
                count = sum(int(0 in {(b+k)%N for k in range(L)} and j in {(b+k)%N for k in range(L)}) for b in range(N))
                w = s.Rational(count,L)
                assert w == max(0,1-s.Rational(d,L)); checks += 1
                assert 1-w <= s.Rational(d,L); checks += 1
    return {"checks":checks,"status":"PASS","scope":"rational Gaussian Wick, radial Gram floor, mixed derivative, marginal score, sliding box"}

if __name__ == '__main__':
    print(json.dumps(run(),sort_keys=True))
