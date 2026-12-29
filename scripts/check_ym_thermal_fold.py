"""Exact finite thermal fold controls for commuting spectral cuts Q.

D is a real marked block. S is the positive diagonal transfer in its eigenbasis.
These checks concern the trace inequalities only.
"""
from itertools import product
from sympy import Matrix, Rational as R, diag, trace, zeros


def check(S, D, f, r, v, n, d):
    assert n in (2, 4, 8) and 0 <= d <= v
    L = n * (2*f + r + v)
    B = D * S**r * D.T
    scalar = S.rows == 1
    Z = trace(S**L)
    raw = trace((B*S**v)**n)
    assert raw >= 0 and Z > 0
    Rn = raw/Z
    fixed = trace((B*S**d)**(n-1)*B*S**(n*v-(n-1)*d))
    count = strict = 0
    b, a, k = B, v, n
    while k > 1:
        before = trace((b*S**a)**k)
        b, a, k = b*S**d*b, 2*a-d, k//2
        after = trace((b*S**a)**k)
        assert raw <= before <= after <= fixed
        if scalar or d == v:
            assert before == after
        strict += int(bool(before < after))
        count += 1
    assert after == fixed
    for mask in product((0, 1), repeat=S.rows):
        Q = diag(*mask)
        w = trace(Q*S**L)/Z
        C = trace(Q*S**(L-2*f-r)*B)/Z
        assert 0 <= C**n <= w**(n-1)*Rn
        if scalar or Q == zeros(S.rows):
            assert C**n == w**(n-1)*Rn
        count += 1
    return count, strict


def main():
    count = strict = 0
    for S, D in [
        (diag(R(2, 3)), Matrix([[R(-3, 5)]])),
        (diag(1, R(2, 3), R(1, 5)), Matrix([[1, -2, 3], [2, 1, 0], [-1, 0, 1]])/4),
        (diag(1, R(1, 2), 0), Matrix([[1, 1, 0], [-2, 1, 1], [1, 0, -1]])/3),
    ]:
        if S.rows > 1:
            assert D != D.T and S*D != D*S
        for (f, r, v), n in product([(0, 0, 1), (1, 2, 3), (2, 1, 0)], (2, 4, 8)):
            for d in range(v+1):
                c, t = check(S, D, f, r, v, n, d)
                count += c
                strict += t
    assert strict > 0
    print(f"PASS {count} exact fold steps and cut bounds, {strict} strict fold steps")


if __name__ == "__main__":
    main()
