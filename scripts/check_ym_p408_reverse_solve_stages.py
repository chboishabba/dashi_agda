#!/usr/bin/env python3
"""Exact finite rational checks for derivable P.408 reverse-solve stages.

Provenance / attribution
------------------------
Source thread and controlling scope: DASHI YM Clay terminal reverse-solve,
entry #1557 162380b9d55fabc00ba27bfe720c29723526565e.

Controlling documents (external source claim / DASHI reconstruction boundary):
  Docs/roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md
  Docs/roadmaps/YMClaySelectedActorCompletionPlan20261207.md
  Docs/physics/YMClayTerminalReferenceSkeletonDecimation20261208.md
The P.408/P.98 stage labels (L1-L7) are DASHI reconstruction labels used by
those documents; they are not claims attributed to any external author here.

What this checks
----------------
These are exact algebraic identities on finite rational sample spaces. They
verify the *derivable* stage algebra only:

  L2  connected boundary row additivity:
        Cov_s(sum_B U_B, a_i) = sum_B Cov_s(U_B, a_i)   for every S=s
  L4  forcing-kernel second-cumulant recursion:
        K_{j+1} = T (x) T K_j + Cov(T X_j, D_j)
                             + Cov(D_j, T X_j) + Cov(D_j)
        for X_{j+1} = T X_j + D_j
  L6  dimensionless gap budget telescoping:
        gamma_N / a_N = gamma_0 / a_0 - sum_{j=0}^{N-1} l_j / a_j
        for a_j = a_0 2^{-j},  gamma_{j+1} = (gamma_j - l_j) / 2

What this does NOT do
---------------------
- It does not establish the nonperturbative infrared producer (common physical
  q_G < 1) that the controlling documents record as the single OPEN stage (L5).
- It is not an Agda/Lean kernel receipt, not an analytic acceptance, and not
  a Clay/conjecture promotion. Both Clay flags remain false.
- It does not use or replace the source proof bodies; it only replays the stage
  algebra exactly over the rationals.

Per repository operational policy no Agda/Lean invocation is performed here.
"""
from fractions import Fraction as F


def mean(p, xs):
    return sum(pi * x for pi, x in zip(p, xs))


def cov(p, xs, ys):
    mx, my = mean(p, xs), mean(p, ys)
    return sum(pi * (x - mx) * (y - my) for pi, x, y in zip(p, xs, ys))


def check_l2_connected_row():
    # Two conditioning values S in {0,1}; three blocks per S.
    dists = {
        0: [F(1, 2), F(1, 3), F(1, 6)],
        1: [F(1, 4), F(1, 4), F(1, 2)],
    }
    blocks = [
        [F(1), F(-2), F(3)],      # U_1(k)
        [F(0), F(5), F(-1)],      # U_2(k)
        [F(-3), F(2), F(4)],      # U_3(k)
    ]
    a = [F(2), F(-1), F(0), ]     # a_i(k) placeholder; overridden below
    a = [F(2), F(-1), F(0)]
    for s, p in dists.items():
        usum = [sum(b[k] for b in blocks) for k in range(3)]
        lhs = cov(p, usum, a)
        rhs = sum(cov(p, b, a) for b in blocks)
        assert lhs == rhs, (s, lhs, rhs)
    return "L2 connected-row additivity: OK (all S)"


def check_l4_kernel_recursion():
    # Finite sample space of 4 outcomes; S-independent law for the algebra.
    p = [F(1, 5), F(1, 5), F(3, 10), F(3, 10)]
    T = [[F(1), F(2)], [F(-1), F(1)]]
    # X0 random 2-vectors (per outcome), D random 2-vectors (per outcome)
    X0 = [(F(1), F(0)), (F(-2), F(3)), (F(0), F(1)), (F(4), F(-1))]
    D = [(F(0), F(1)), (F(1), F(-1)), (F(2), F(0)), (F(-1), F(3))]

    def matvec(M, v):
        return (M[0][0] * v[0] + M[0][1] * v[1],
                M[1][0] * v[0] + M[1][1] * v[1])

    TX0 = [matvec(T, x) for x in X0]
    X1 = [(TX0[k][0] + D[k][0], TX0[k][1] + D[k][1]) for k in range(4)]

    def comp(comp_idx, vecs):
        return [v[comp_idx] for v in vecs]

    def cov_mat(A, B):
        return [[cov(p, comp(i, A), comp(j, B)) for j in range(2)] for i in range(2)]

    K0 = cov_mat(X0, X0)
    K1 = cov_mat(X1, X1)
    # T K0 T^T
    TK0 = [[sum(T[i][a] * K0[a][b] for a in range(2)) for b in range(2)] for i in range(2)]
    TK0Tt = [[sum(TK0[i][a] * T[j][a] for a in range(2)) for j in range(2)] for i in range(2)]
    cXT_D = cov_mat(TX0, D)
    cD_XT = cov_mat(D, TX0)
    cD_D = cov_mat(D, D)
    rhs = [[TK0Tt[i][j] + cXT_D[i][j] + cD_XT[i][j] + cD_D[i][j] for j in range(2)] for i in range(2)]
    assert K1 == rhs, (K1, rhs)
    return "L4 kernel recursion K_{j+1}=T K_j T^T + cross terms: OK"


def check_l6_gap_budget():
    a0 = F(7, 3)
    gamma0 = F(5, 1)
    N = 6
    a = [a0 / (2 ** j) for j in range(N + 1)]

    def gamma(j):
        return gamma0

    # pick l_j strictly inside the budget so gamma stays positive on the way
    L = [F(1, 10), F(1, 5), F(3, 10), F(1, 2), F(2, 5), F(1, 2)]
    gam = [gamma0]
    for j in range(N):
        gam.append((gam[-1] - L[j]) / 2)
    lhs = gam[N] / a[N]
    rhs = gamma0 / a0 - sum(L[j] / a[j] for j in range(N))
    assert lhs == rhs, (lhs, rhs)
    # recurrence orientation guard: gamma_{j+1} = (gamma_j - l_j)/2
    assert gam[1] == (gam[0] - L[0]) / 2
    # geometric admissibility of a_j = a0 2^{-j}
    for j in range(N):
        assert a[j + 1] * 2 == a[j]
    return "L6 gap budget telescoping gamma_N/a_N: OK"


def main():
    results = [check_l2_connected_row(),
               check_l4_kernel_recursion(),
               check_l6_gap_budget()]
    for line in results:
        print(line)
    print("Derivable stages L2/L4/L6 PASS (exact rational algebra).")
    print("L5 nonperturbative infrared producer: OPEN (unchanged).")
    print("Both Clay flags: false. Not an Agda/Lean/Kernel receipt.")


if __name__ == "__main__":
    main()
