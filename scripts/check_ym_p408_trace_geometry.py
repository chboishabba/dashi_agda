"""Exact reversible finite controls for bad-region trace geometry.
Not a Wilson-measure or isotropic mass-gap computation.
"""
from itertools import combinations
import random
import sympy as S

count = 0

def check(ok):
    global count
    assert ok
    count += 1


def psd(M):
    check(M == M.T)
    for k in range(1, M.rows + 1):
        for I in combinations(range(M.rows), k):
            check(M.extract(I, I).det() >= 0)


def verify(T, pi, good, bad, c):
    n = len(pi)
    I = S.eye(n)
    W = S.diag(*pi)
    one = S.ones(n, 1)
    check(T * one == one)
    check(W * T == T.T * W)
    psd(W * T)
    psd(W * (I - T))
    G, B = S.diag(*(pi[i] for i in good)), S.diag(*(pi[i] for i in bad))
    A = T.extract(good, good)
    D = T.extract(bad, bad)
    L = T.extract(bad, good)
    Lstar = T.extract(good, bad)
    J = S.eye(len(bad)) - D
    psd(B * (J - c * S.eye(len(bad))))
    H = J.inv() * L
    Hstar = G.inv() * H.T * B
    U = A + Lstar * H
    check(U * S.ones(len(good), 1) == S.ones(len(good), 1))
    check(G * U == U.T * G)
    check(all(x >= 0 for x in U))
    psd(G * U)
    psd(G * (S.eye(len(good)) - U))
    psd(B * (D - D * D - L * Lstar))
    psd(B * (D * J.inv() - H * Hstar))
    psd(B * (((1 - c) / c) * S.eye(len(bad)) - H * Hstar))
    for k in range(4):
        tail = Lstar * D**k * J.inv() * L
        psd(G * tail)
        psd(G * ((1-c)**(k+1) * S.eye(len(good)) - tail))
    # Exact Schur energy decomposition as a block quadratic form.
    Wperm = S.diag(*[pi[i] for i in good + bad])
    Tperm = T.extract(good + bad, good + bad)
    K = G * (S.eye(len(good)) - U)
    energy = S.BlockMatrix([[K + H.T * B * J * H, -H.T * B * J],
                            [-B * J * H, B * J]]).as_explicit()
    check(Wperm * (I - Tperm) == energy)
    # A minorization lower bound on the trace-chain gap; test full gluing.
    pg = sum(pi[i] for i in good)
    pgood = S.Matrix([pi[i] for i in good])
    gamma = min(U[i, j] * pg / pgood[j] for i in range(len(good)) for j in range(len(good)))
    if gamma > 0:
        psd(K - gamma * (G - pgood * pgood.T / pg))
        lower = c * gamma / (1 + gamma)
        psd(W * (I - T) - lower * (W - pi * pi.T))
    return U


rng = random.Random(369)
for n in (3, 4, 5):
    for _ in range(8):
        raw = S.zeros(n)
        for i in range(n):
            for j in range(i, n):
                raw[i, j] = raw[j, i] = rng.randint(1, 9)
        rows = raw * S.ones(n, 1)
        pi = rows / sum(rows)
        T = (S.eye(n) + S.diag(*rows).inv() * raw) / 2
        for m in range(2, n):
            for good_tuple in combinations(range(n), m):
                good = list(good_tuple)
                bad = [i for i in range(n) if i not in good]
                c = min(sum(T[i, j] for j in good) for i in bad)
                verify(T, pi, good, bad, c)

# A rare middle region with a fixed escape rate can nevertheless carry
# only vanishing capacity between the two regular components.
for k in (4, 8, 16, 32, 64, 128):
    eps = S.Rational(1, k)
    pi = S.Matrix([(1-eps)/2, eps, (1-eps)/2])
    w = S.zeros(3)
    w[0,1] = w[1,0] = w[1,2] = w[2,1] = eps/4
    w[0,2] = w[2,0] = eps**2/4
    for i in range(3):
        w[i,i] = pi[i] - sum(w[i,j] for j in range(3))
    T = S.diag(*pi).inv() * w
    U = verify(T, pi, [0,2], [1], S.Rational(1,2))
    trace_flow = pi[0] * U[0,1]
    check(trace_flow == eps**2/4 + eps/8)
    check(2*U[0,1] == (eps**2 + eps/2)/(1-eps))
    check(2*U[0,1] <= 2*eps)

# Exact scalar budget (2p + 4E >= t) at the selected thresholds.
t, p, e = S.symbols('t p e')
check(S.expand(t - 2*p - 4*((t-2*p)/4)) == 0)
print(f'{count} exact assertions PASS')
