"""Finite rational tests of the TG141 transfer-band obstruction.

DASHI, extending TG116 WT7–8 and TG141 OG1–5 (dashi_agda@5a58e8d0).
Wilson, "Confinement of quarks", DOI 10.1103/PhysRevD.10.2445.
Lüscher, "Construction of a selfadjoint, strictly positive transfer matrix
for Euclidean lattice gauge theories", DOI 10.1007/BF01614090.

H models the SU(2) fundamental character recursion, cut at the last label.
T has factorial decay by design. It is not a Wilson transfer integral.
The test exercises a commuting positive multiplier M, conjugation, dyadic
bands and the exact Jensen remainder. It yields no uniform physical gap.
"""
from sympy import Matrix, Poly, Rational, diag, eye, factorial, kronecker_product, symbols


def dot(a, b):
    return sum(a.multiply_elementwise(b))


def dyadic_index(x):
    """Index of [2^k, 2^(k+1)), including negative k, with exact comparisons."""
    assert x > 0
    k = int(x.p).bit_length() - int(x.q).bit_length()
    return k - int(bool(x < Rational(2)**k))


def multiply(left, right):
    corners = [a*b for a in left for b in right]
    return min(corners), max(corners)


def evaluate(poly, interval):
    """Rational Horner enclosure, no floating eigenvectors or tolerances."""
    lo = hi = 0
    for c in poly.all_coeffs():
        a, b = multiply((lo, hi), interval)
        lo, hi = a+c, b+c
    return lo, hi


def exact_bandwidth(K, H):
    # The first column of adj(xI-K) is an eigenvector at a simple root
    # when nonzero. Prove that the extreme blocks actually communicate.
    x = symbols("x")
    roots = K.charpoly(x).intervals(eps=Rational(1, 2**200))
    assert len(roots) == K.rows and all(order == 1 for _, order in roots)
    intervals = [i for i, _ in roots]
    for lo, hi in intervals:
        assert dyadic_index(lo) == dyadic_index(hi)
    column = (x*eye(K.rows)-K).adjugate()[:, 0]
    low = [evaluate(Poly(p, x), intervals[0]) for p in column]
    high = [evaluate(Poly(p, x), intervals[-1]) for p in H*column]
    terms = [multiply(a, b) for a, b in zip(low, high)]
    assert sum(t[0] for t in terms) > 0 or sum(t[1] for t in terms) < 0
    return dyadic_index(intervals[-1][0]) - dyadic_index(intervals[0][0])


def band_constant(d):
    # At offset k, the orthogonal block sum has norm at most 2^(d+1)||H||.
    return (2*d+1)*2**(d+1)


def jensen(K, H):
    # TG116 with b=2 and both pads 1. Common partition cancels in E/D.
    S = K*K
    X = S*(H*S-S*H)*S
    Y = K*(S*S*H+H*S*S-2*S*H*S)*K
    D, E = dot(X, X), dot(Y, Y)
    assert D > 0
    n = K.rows
    inverse_sum = (kronecker_product(S, eye(n))+kronecker_product(eye(n), S)).inv()

    def contrast(U):
        result = (inverse_sum*(S*U-U*S).reshape(n*n, 1)).reshape(n, n)
        assert S*result+result*S == S*U-U*S
        return result

    CX = contrast(X)
    q = dot(CX, CX)/D
    assert 0 < q < 1
    residual = contrast(CX)-q*X
    assert dot(X, residual) == 0
    # E/D - 4q/(1-q) = 4 E_rho[(t-q)^2/(1-t)]/(1-q)^2,
    # where t is the squared contrast. Evaluate via left/right multiplication.
    U = S*residual+residual*S
    Sinv = S.inv()
    weighted = dot(U, Sinv*U*Sinv)/4
    assert weighted >= dot(residual, residual)
    assert E/D-4*q/(1-q) == 4*weighted/(D*(1-q)**2)
    assert (weighted > 0) == (n > 2)


def fixture(n):
    H = Matrix(n, n, lambda i, j: int(abs(i-j) == 1))
    M = eye(n)+H/4
    T = diag(*(Rational(1, 16**i*factorial(i)) for i in range(n)))
    K = M*T*M
    assert M*H == H*M and M.is_positive_definite and K.is_positive_definite
    assert K*H != H*K
    A = K.inv()*H*K
    B = T.inv()*H*T
    assert M*A*M.inv() == B and M*A*M.inv() != B.T
    # A positive multiplier need not preserve H. Omitting commutation fails.
    bad = diag(2, *([1]*(n-1)))
    altered = bad*T*bad
    assert bad*altered.inv()*H*altered*bad.inv() != B
    assert [B[i+1, i] for i in range(n-1)] == [16*(i+1) for i in range(n-1)]
    # ||H|| <= 2 by the row and column sums. Thus cond(M) <= 3.
    # The adjacent coefficient alone rules out each d with 6 C(d) below it.
    bandwidth = exact_bandwidth(K, H)
    excluded = [d for d in range(bandwidth+1) if B[n-1, n-2] > 6*band_constant(d)]
    assert excluded and max(excluded) < bandwidth
    # Direct finite check: max entry <= operator norm <= Frobenius norm.
    # Here ||H|| >= 1, so the last upper check is stronger than needed.
    assert B[n-1, n-2]**2 <= 9*dot(A, A)
    assert dot(A, A) <= band_constant(bandwidth)**2
    jensen(K, H)
    return bandwidth


def crossing(n, R, b, u, v):
    """Test an ordered crossing with a real discarded sector in the K basis."""
    start = Rational(3, 4)
    eps = start/R**(n+1)
    lam = [Rational(1)] + [start/R**j for j in range(n+2)] + [eps/2]
    size = len(lam)
    K = diag(*lam)
    H = Matrix(size, size, lambda i, k: int(bool(abs(i-k) <= 1)))
    # Include a repeated crossing, a shorter jump and a path via a discarded
    # state. Compression at each step differs from compression at the end.
    H[1, 3] = H[3, 1] = -1
    H[1, -2] = H[-2, 1] = 1
    H[1, -1] = H[-1, 1] = 1
    H /= 6
    assert H == H.T and max(sum(map(abs, H.row(i))) for i in range(size)) <= 1

    def projector(cut):
        return diag(*(int(bool(x >= cut)) for x in lam))

    U = projector(eps)
    P = [projector(start/R**j) for j in range(n+1)]
    psi = eye(size)[:, 1]
    assert P[0]*psi == psi and K*psi == start*psi and U*P[n] == P[n]
    assert U*H**n*psi != (U*H*U)**n*psi
    state = psi
    lost = total = 0
    seen = set()
    floor = eps**(2*u+b)*(start/R**(n-1))**(2*v+3*b)*(1-R**(-b))**2
    decay = R**(-(v+3*b//2))
    history = []
    for j in range(1, n+1):
        jump = (U-P[j])*H*P[j-1]
        cost = dot(jump, jump)
        total += cost
        state = U*H*U*state
        tail = (U-P[j])*state
        delta2 = dot(tail, tail)
        # sqrt(delta2) <= sqrt(lost) + sqrt(cost), without radical rounding.
        assert delta2 <= lost+cost or (delta2-lost-cost)**2 <= 4*lost*cost
        assert dot(state, state) <= 1 and delta2 <= j*total
        lost = delta2
        local_floor = floor / decay**(2*(n-j))
        history.append((cost, delta2))
        for i, k in jump.todok():
            a, c = lam[i], lam[k]
            assert eps <= a < c/R and c >= start/R**(n-1)
            weight = a**(2*u+b)*c**(2*v+b)*(a**b-c**b)**2
            assert weight >= local_floor >= floor
            seen.add((i, k))

    assert lost > 0 and (1, size-2) not in seen
    # Keep one copy of each ordered crossing, even if many steps see it.
    mass = sum(H[i, k]**2 for i, k in seen)
    assert mass < total <= n*mass
    S = K**b
    X = K**(u+b//2)*(H*S-S*H)*K**(v+b//2)
    Y = K**u*(S*S*H+H*S*S-2*S*H*S)*K**v
    far = sum(X[i, k]**2 for i, k in seen)
    assert 0 < floor*lost/n**2 <= floor*mass <= far <= dot(X, X)
    assert dot(Y, Y) >= (R**b+R**(-b)-2)*far
    # Keep the stronger weight at early crossings. The sum of inverse
    # square roots is geometric even if one pair crosses at every step.
    factor = 0
    for j, (cost, delta2) in enumerate(history, 1):
        assert floor*cost <= far*decay**(2*(n-j))
        factor += decay**(n-j)
        assert floor*delta2 <= far*factor**2
    assert factor == (1-decay**n)/(1-decay) < n
    assert floor*lost/n**2 < floor*lost/factor**2 <= far


if __name__ == "__main__":
    for steps in (2, 3, 5):
        for ratio in (Rational(3, 2), Rational(3)):
            for params in ((2, 0, 3), (2, 3, 0), (4, 1, 2)):
                crossing(steps, ratio, *params)
    bands = [fixture(n) for n in range(2, 7)]
    assert bands == sorted(set(bands))
    # Along this single factorial trajectory, find the first adjacent pair
    # ruling out each fixed bandwidth without building huge truncations.
    for d in range(64):
        i = 6*band_constant(d)//16
        assert 16*i <= 6*band_constant(d) < 16*(i+1)
    print("Wilson-band rational models PASS, dyadic widths", bands,
          "and Jensen equality in dimension 2, strict in dimensions 3–6; 18 crossing fixtures")
