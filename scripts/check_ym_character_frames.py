"""Exact C3 projection and spatial translation tests on a three-momentum orbit."""
from itertools import combinations
from sympy import I, Matrix, Rational, diag, expand, eye, sqrt, zeros


def phase(t):
    """Rational unit circle parametrization."""
    return (1-t*t+2*I*t)/(1+t*t)


def check(z, q):
    U = Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    T = diag(*z)
    omega = (-1+I*sqrt(3))/2
    P = sum((omega**((-q*k) % 3)*U**k for k in range(3)), zeros(3))/3
    assert (P*P-P).expand() == zeros(3) and (P.H-P).expand() == zeros(3)
    assert (U*P-omega**q*P).expand() == zeros(3)
    assert (T.H*T).expand() == eye(3)
    stack = Matrix.vstack(*(P*T**k for k in range(3)))
    # Three rotated translates, as opposed to three collinear translates.
    Ts = [U**k*T*U.T**k for k in range(3)]
    cyclic = sum((A.H*P*A for A in Ts), zeros(3)).expand()
    parts = zeros(3)
    for r in range(3):
        R = sum((omega**((-r*k) % 3)*U**k for k in range(3)), zeros(3))/3
        M = sum((omega**(((r-q)*k) % 3)*A for k,A in enumerate(Ts)), zeros(3))/3
        assert (P*T*R-M*R).expand() == zeros(3)
        parts += 3*R.H*M.H*M*R
    assert (cyclic-parts).expand() == zeros(3)
    gram = (stack.H*stack).expand()
    expected = Rational(1, 27)
    for a, b in combinations(z, 2):
        expected *= expand((a-b)*(a-b).conjugate())
    assert gram.trace() == 3 and expand(gram.det()) == expected
    rank = len(set(z))
    assert (expected == 0) == (rank < 3)
    if rank < 3:
        assert gram.rank() == rank
    # Check Gram >= (det Gram / 9) I by all nonempty principal minors.
    shifted = gram-expected*eye(3)/9
    for size in (1, 2, 3):
        for idx in combinations(range(3), size):
            assert expand(shifted.extract(idx, idx).det()) >= 0
    return expected


def main():
    a, b, c = (phase(t) for t in (Rational(1, 3), Rational(-3, 5), Rational(7, 4)))
    near = phase(Rational(1, 3)+Rational(1, 10**6))
    fixtures = [(a, b, c), (a, near, c), (a, a, c), (a, b, a), (b, c, c), (a, a, a)]
    from sympy import symbols
    x, y = symbols("x y", real=True)
    w = (-1+I*sqrt(3))/2
    tangent = (x+w*y+w**2*(-x-y))/3
    assert expand(6*tangent*tangent.conjugate()-x*x-y*y-(x+y)**2) == 0
    for q in range(3):
        ordinary, close, *collisions = [check(z, q) for z in fixtures]
        assert 0 < close < ordinary and all(d == 0 for d in collisions)
    print("PASS 18 exact C3 character frames including 12 singular and 3 near-collision cases")


if __name__ == "__main__":
    main()
