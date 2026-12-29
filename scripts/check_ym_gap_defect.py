"""Audit of the transfer-gap argument, not a Wilson-law counterexample.

Mir Faizal and Arshid Shabir, Reflection-Positive Construction of a
Four-Dimensional SU(N) Yang-Mills Theory with Mass Gap and Confinement,
https://arxiv.org/abs/2606.19362v1, §§5.1–5.2, Theorems 5.4–5.6,
(5.31)–(5.37), (5.43)–(5.44). The controls below are DASHI extensions.

Take a_k=2^k, V=I, D=0, T=Π+λQ with Π the uniform vacuum projector
and Q=I−Π. Then T is symmetric, strictly positive entrywise and positive
definite for 0<λ<1. The vacuum is fixed and E=(λ_next−λ²)Q. All
following chains square or increase the nonvacuum eigenvalue relative
to squaring. Hence (5.33) is saturated. They test the algebraic implication
of operator bounds alone. No spatial collar, RG map or gauge dynamics is
asserted for these examples.

Use binary exponents h_k=−log₂ λ_k. In units of ln 2 the gap is h_k/2^k
and the exact loss is (2h_k−h_next)/2^{k+1}. The repair of (5.35) uses
  r_k=||E_k||/λ_k²,   cost_k=log(1+r_k)/a_{k+1}.
For positive λ_k, the bound Δ_n ≥ Δ_0−sum_{k<n}cost_k follows by taking
logs of (5.33). A strictly positive certified floor requires a strict
budget sum cost_k < Δ_0 for THIS argument. Summability alone need not
give it. For these scalar examples 1+r_k=2^{2h_k−h_next} exactly.

If h_k=k+1 then ||E_k||=2^{-k-2}−2^{-2k-2} and r_k=2^k−1.
The norm sum is 1/6, yet the true losses k/2^{k+1} in ln 2 units
sum to one, exactly exhausting the initial gap. They are bounded by
(3/4)^k since (3/2)^k≥1+k/2. This refutes strict positivity under
(5.43) plus summability. Taking h_k=2^k+k+1 gives the same relative
budget but initial gap 2 ln 2 and surviving floor ln 2.

For one late reset at j, set h_k=2^k until k=j, h_{j+1}=j+2, then
double forever. The absolute error is bounded by 2^{-j-2} but the
loss approaches ln 2. A single chain can reset at k=n! for every n≥3,
doubling h elsewhere. At k=n!, p=(n−1)!, n≥4, the loss in ln 2 units
is (p+2)/2^{p+1}−(k+2)/2^{k+1} ≥ 2^{-p-1}, since k+2 ≤ 2^{k-p}
for k≥24 and p≤k/4. Its kth root tends to one, ruling out every
fixed geometric envelope Cθ^k for the loss despite geometric norm errors.
This isolates the missing scale comparison between (5.36) and (5.37).
"""

from fractions import Fraction as F
from math import factorial

import sympy as sp


def check_pointwise():
    """Dropping −D works for Rayleigh quotients of PSD B, not vector norms."""
    one, e, f, g = (sp.Matrix(row)/2 for row in (
        (1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)))
    proj = lambda x: x*x.T
    T = proj(one) + proj(e)/2 + proj(f)/8 + proj(g)/16
    A = T**2
    D = proj(2*e+f)/96
    B = A-D
    for M in (T, A, B):
        assert M.is_positive_definite and min(M) > 0 and M*one == one
    assert D.is_positive_semidefinite and D*one == sp.zeros(4, 1)
    assert A*D != D*A and (B*f).dot(B*f) > (A*f).dot(A*f)
    # B≤A on Q implies ||B|Q||≤||A|Q||=1/4 despite the failed (5.32).
    Q = sp.eye(4)-proj(one)
    assert (Q/4-Q*B*Q).is_positive_semidefinite


def check_scale():
    # With λ_k=exp(−2 a_k), Δ_k=2 and the transfer squares exactly.
    a = sp.symbols("a", positive=True)
    assert sp.simplify(-sp.log(sp.exp(-2*a))/a) == 2
    assert sp.simplify(sp.exp(2*a)/sp.exp(a)) == sp.exp(a)
    assert sp.diff(sp.exp(a), a).is_positive and sp.exp(0) == 1
    k = sp.symbols("k", integer=True, nonnegative=True)
    assert sp.limit(sp.exp(2**(k+1)), k, sp.oo) == sp.oo
    assert sp.limit((k+1)/2**k, k, sp.oo) == 0
    assert sp.summation(k/2**(k+1), (k, 0, sp.oo)) == 1
    assert sp.summation(2**(-k-2)-2**(-2*k-2), (k, 0, sp.oo)) == sp.Rational(1, 6)


def loss(k, h, next_h):
    """Use logarithmic coordinates even when λ would underflow."""
    assert 0 < next_h <= 2*h
    # At a reset ||E_k|| ≤ λ_next ≤ 2^{−k−2}. Otherwise E_k=0.
    assert next_h == 2*h or next_h >= k+2
    cost = F(2*h-next_h, 2**(k+1))
    assert F(next_h, 2**(k+1)) == F(h, 2**k)-cost
    return cost


def matrices(k, h, next_h):
    Pi = sp.ones(2)/2
    Q = sp.eye(2)-Pi
    lam, nxt = sp.Rational(1, 2**h), sp.Rational(1, 2**next_h)
    T, B = Pi+lam*Q, Pi+nxt*Q
    for M in (T, B):
        assert M.T == M and M*Pi == Pi and min(M) > 0 and M.det() > 0
    err = nxt-lam**2
    E = err*Q
    assert E*Pi == sp.zeros(2) and B == T**2 + E
    assert 0 <= err <= sp.Rational(1, 2**(k+2))
    # Orthogonal projection Q has norm one. Verify the relative log cost
    # before taking logs, without rounding λ or subtracting tiny floats.
    assert 1 + err/lam**2 == 2**(2*h-next_h)
    assert loss(k, h, next_h)*2**(k+1) == 2*h-next_h


def check_budget():
    for floor in (0, 1):
        spent = F(0)
        for k in range(80):
            h = floor*2**k + k+1
            next_h = floor*2**(k+1) + k+2
            cost = loss(k, h, next_h)
            assert cost == F(k, 2**(k+1)) <= F(3, 4)**k
            assert 2**(2*h-next_h)-1 == 2**k-1
            spent += cost
            assert floor+1-spent == floor + F(k+2, 2**(k+1))
            if k < 10 or not floor:
                matrices(k, h, next_h)


def check_resets():
    for j in (3, 6, 9, 16, 64, 256):
        h = 1
        for k in range(j+4):
            next_h = j+2 if k == j else 2*h
            cost = loss(k, h, next_h)
            if k == j:
                assert cost == 1-F(j+2, 2**(j+1)) > F(1, 2)
            else:
                assert cost == 0
            if j <= 9:
                matrices(k, h, next_h)
            h = next_h
        assert F(h, 2**(j+4)) == F(j+2, 2**(j+1))

    # At k=n! the previous reset was at p=(n−1)! followed by k−p−1
    # exact squarings. This computes each drop without expanding T.
    for n in range(4, 10):
        k, p = factorial(n), factorial(n-1)
        h = (p+2)*2**(k-p-1)
        cost = loss(k, h, k+2)
        assert cost == F(p+2, 2**(p+1))-F(k+2, 2**(k+1))
        assert cost >= F(1, 2**(p+1)) and k+2 <= 2**(k-p)


if __name__ == "__main__":
    check_pointwise()
    check_scale()
    check_budget()
    check_resets()
    print("PASS pointwise countercontrol, scale, relative budgets, late and sparse resets")
