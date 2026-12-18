"""TG142. Exact endpoint acquisition on an open two-square Z2 Wilson strip.

Wilson, Confinement of quarks, doi:10.1103/PhysRevD.10.2445 (action).
DASHI TG140 OD1–3 and TG141 OG1–5 (physical dual). This finite group
calculation is a DASHI test, with no compact simple group or continuum claim.
Run with Python and SymPy. Only the final display uses decimals.
"""
from itertools import product

from sympy import Matrix, Rational, Symbol, diag, eye, ones, zeros


# Each flux is a product of four link signs. The shared link cancels in PQ.
FLUX = tuple(product((1, -1), repeat=2))
P, Q = (Matrix(values) for values in zip(*FLUX))
LOOPS = P, Q, P.multiply_elementwise(Q)


def transfer(r, s):
    """r=exp(beta_temporal), s=exp(beta_spatial). Omit global scalars."""
    # In temporal gauge the seven edge differences are the temporal plaquettes.
    # Fix either slice. Summing differences with two specified fluxes sums
    # precisely the gauge orbit of the other slice (6 vertices, 1 global sign).
    counts = dict.fromkeys(FLUX, 0)
    weights = dict.fromkeys(FLUX, 0)
    for links in product((1, -1), repeat=7):
        a, b, c, shared, d, e, f = links
        change = (a*b*c*shared, shared*d*e*f)
        counts[change] += 1
        weights[change] += r ** (2 * links.count(1))
    assert set(counts.values()) == {32}
    T = Matrix([[weights[p*x, q*y] for x, y in FLUX] for p, q in FLUX])
    # Independent character expansion. The three Wilson loops have lengths
    # 4, 4, 6. Independent plaquettes would falsely give length 8 for PQ.
    for loop, length in zip((ones(4, 1), *LOOPS), (0, 4, 4, 6)):
        assert (T*loop - (r*r+1)**(7-length) * (r*r-1)**length * loop).expand() == zeros(4, 1)
    # Each spatial plaquette contributes half its action at each time edge.
    S = diag(*(s ** pair.count(1) for pair in FLUX))
    K = S*T*S
    return K


def columns(matrices):
    return Matrix.hstack(*(matrix.reshape(16, 1) for matrix in matrices))


def endpoint_grams(K, pad, b=2):
    """All three source directions at once. X,Y omit the common 1/sqrt(Z)."""
    assert K.is_positive_definite and min(K) > 0
    assert pad >= 0 and b > 0 and b % 2 == 0
    L = 2*pad + 2*b
    B, short, long = K**b, K**(L-b), K**(L+b)
    half = K**(b//2)
    Z = (K**(2*L)).trace()
    assert (short*long).trace() == Z
    X, Y = [], []
    for loop in LOOPS:
        H = diag(*loop)
        J = H*B - B*H
        R = J*B - B*J
        W = K**(pad + b//2)
        x, y = W*J*W, K**pad*R*K**pad
        assert B*x - x*B == -half*y*half
        X.append(x)
        Y.append(y)
    X, Y = columns(X), columns(Y)
    D, E = X.T*X, Y.T*Y
    assert D.is_positive_definite and E.is_positive_definite

    # Walsh basis for unordered pairs, excluding the constant. Each prefix
    # is independent even after centering under the strictly positive law.
    unit = ones(4, 1)
    additive = [h*unit.T + unit*h.T for h in LOOPS]
    relative = [h*h.T for h in LOOPS]
    mixed = [h*j.T + j*h.T for i, h in enumerate(LOOPS) for j in LOOPS[:i]]
    A, B_right, midpoint = [], [], []
    for g in additive + relative + mixed:
        # Scale by Z to avoid division. Multiplication by K^L cancels
        # the TG140 extension denominators in the physical inner product.
        raw = short.multiply_elementwise(g)
        z = Z*raw - (raw*long).trace()*short
        assert (z*long).trace() == 0
        A.append(B*z)
        B_right.append(z*B)
        midpoint.append(half*z*half)
    a, b_right, w = map(columns, (A, B_right, midpoint))
    m = (a-b_right).T*X
    assert m == -w.T*Y
    C = (a+b_right).T*(a+b_right)
    cross = a.T*b_right
    assert cross == w.T*w
    assert C - 4*cross == (a-b_right).T*(a-b_right)
    return D, E, m, C, cross


def lower_edge(M, D, digits=6):
    """Bracket inf_h h'Mh/h'Dh to one decimal unit in the last place."""
    scale = 10**digits
    # Sylvester's criterion on a real symmetric 3 by 3 matrix.
    def below(n):
        T = scale*M - n*D
        return T[0, 0] > 0 and T[:2, :2].det() > 0 and T.det() > 0

    assert M == M.T and below(0)
    lo, hi = 0, scale
    while below(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if below(mid):
            lo = mid
        else:
            hi = mid
    return Rational(lo, scale), Rational(hi, scale)


def psd(M):
    """All principal minors, including non-leading ones, in source dimension 3."""
    return (M == M.T and all(M[i, i] >= 0 for i in range(3))
            and all(M[i, i]*M[j, j] >= M[i, j]**2 for i in range(3) for j in range(i))
            and M.det() >= 0)


def evaluate(r, s, pad):
    # A common integer scaling does not change any normalized quotient.
    K = transfer(r, s) * Rational(s).q**4
    D, E, m, C, cross = endpoint_grams(K, pad)
    estimates = {}
    old = old_cross = zeros(3)
    for size, name in ((3, "additive"), (6, "relative"), (9, "all")):
        rhs = m[:size, :]
        def fit(cost):
            return rhs.T*cost[:size, :size].inv(method="DM")*rhs
        physical, sharp = 4*fit(C), fit(cross)
        assert psd(physical-old)
        assert psd(sharp-old_cross)
        assert psd(sharp-physical)
        assert psd(E-sharp)
        captured = (1, 1) if sharp == E else lower_edge(sharp, E)
        estimates[name] = lower_edge(physical, D), lower_edge(sharp, D), captured
        old, old_cross = physical, sharp
    assert sharp == E
    return estimates


def slow_limit():
    """Leading coefficients on a genuinely coupled, anisotropic slow family.

    t = exp(-beta_temporal), exp(beta_spatial) = 1+t/2. The period stays
    fixed in lattice units. This family is not a fixed physical clock.
    """
    t = Symbol("t", positive=True)
    K = (t**14 * transfer(1/t, 1+t/2)).applyfunc(lambda x: x.expand())
    def coeff(n):
        return K.applyfunc(lambda x: x.coeff(t, n))

    S = diag(*(pair.count(1) for pair in FLUX))
    F = Matrix([[{0: 0, 1: 3, 2: 1}[sum(a != b for a, b in zip(x, y))]
                 for y in FLUX] for x in FLUX])
    assert coeff(0) == eye(4) and coeff(1) == S
    assert (coeff(2)-F).is_diagonal()
    # K^2 has first coefficient 2S and off-diagonal second coefficient 2F.
    # The zeroth coefficient commutes with every matrix. The first nonzero
    # commutators therefore start at degrees 2 and 3, unaffected by pads.
    def comm(a, b):
        return a*b - b*a

    first = [comm(diag(*loop), 2*F) for loop in LOOPS]
    x = columns(first)
    y = columns([comm(j, 2*S) for j in first])
    D, E = x.T*x, y.T*y
    assert D == diag(640, 640, 1152)
    assert E == Matrix([[2816, 512, 0], [512, 2816, 0], [0, 0, 4608]])
    # The normalized ratio E/D divided by t^2 has these three limits.
    for h, value in zip((P-Q, P+Q, LOOPS[2]), (Rational(18, 5), Rational(26, 5), 4)):
        source = Matrix.hstack(*LOOPS).T*h
        assert E*source == value*D*source

    # For additive tests the leading columns span the traceless diagonal.
    # For a relative product subtract 1 first. The diagonal then vanishes,
    # centering costs O(t^4), and the first off-diagonal term is proportional
    # to t^2 F_ij (g_ij - 1). Both transported costs tend to the same Gram
    # after dividing C by four. These limiting columns stay independent.
    add = columns([diag(*loop) for loop in LOOPS])
    rel = columns([F.multiply_elementwise(h*h.T-ones(4)) for h in LOOPS])
    both = add.row_join(rel)
    assert add.T*y == zeros(3)
    projected = y.T*both*(both.T*both).inv()*both.T*y
    assert projected == Matrix([[2560, 256, 0], [256, 2560, 0], [0, 0, 0]])
    # PQ, the enclosing six-edge loop, is missed at leading order. A mixed
    # product removes this loss. Cancel its diagonal by an additive test.
    # For PQ the needed products pair one plaquette with the enclosing loop.
    def off_diagonal(a, b):
        ab = a.multiply_elementwise(b)
        return F.multiply_elementwise(a*b.T+b*a.T-ab*ones(1, 4)-ones(4, 1)*ab.T)

    assert y == 2*columns([off_diagonal(P+Q, h) for h in LOOPS])
    full = both.row_join(columns([off_diagonal(a, b) for i, a in enumerate(LOOPS)
                                  for b in LOOPS[:i]]))
    assert full.rank() == 9 and full.row_join(y).rank() == 9


if __name__ == "__main__":
    slow_limit()
    print("Exact slow-family coefficients PASS. Worst source bounds within 1e-6.")
    print("exp(beta_t) exp(beta_s) pad dictionary 4*sum/D cross/D cross/E")
    for r, s, pad in ((2, 2, 1), (10, Rational(21, 20), 1)):
        result = evaluate(r, s, pad)
        for name, bounds in result.items():
            print(f"{r:11} {str(s):>11} {pad:3d} {name:10s}",
                  " ".join(f"{float(lo):.6f}" for lo, hi in bounds))
        if r == 10:
            for axis in range(3):
                a, b, c = [entry[axis] for entry in result.values()]
                assert a[1] < b[0] and b[1] < c[0]
