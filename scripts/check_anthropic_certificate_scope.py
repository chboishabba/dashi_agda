"""Count upstream certificate part obligations, not claims or verifier runs.
Classical Gaussian binomial coefficients; Anthropic Construction 24.6.
Public dimension-only controls, no cryptographic instance data.
"""
from itertools import combinations
from math import prod


def gaussian(d, g):
    if not 0 <= g <= d:
        return 0
    num = prod((1 << (d-i))-1 for i in range(g))
    den = prod((1 << (g-i))-1 for i in range(g))
    assert num % den == 0
    return num // den


def rref_count(d, g):
    # Every pivot set permits free entries only to the right of its
    # pivot, excluding every pivot column. Each assignment is unique.
    return sum(1 << sum(d-1-p-(g-1-i) for i, p in enumerate(P))
               for P in combinations(range(d), g))


def run():
    checks = 0
    for d in range(1, 13):
        for g in range(d+1):
            a = gaussian(d, g)
            assert a == rref_count(d, g)
            assert a == gaussian(d, d-g)
            assert a == gaussian(d-1, g) + (1 << (d-g))*gaussian(d-1, g-1)
            checks += 3
        print(d, sum(gaussian(d, g) for g in range(1, d)))
    # Upstream two_pow_halfLog: 2^halfLog(n) = (n+1)//2 for power-of-two n.
    for a in range(9):
        n = 1 << a
        N = 1 << max(0, a-1)
        assert N == (n+1)//2
        checks += 1
        for k in range(1, 9):
            delta = k*n//N
            assert delta == (k if n == 1 else 2*k)
            assert (delta == 1) == (n == 1 and k == 1)
            checks += 2
    print('PASS', checks, 'dimension/count checks; no certificate or verifier execution')


if __name__ == '__main__':
    run()
