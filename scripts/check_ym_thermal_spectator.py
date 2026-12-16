"""P.29 exact one-copy comparison in transfer eigenbases. No Wilson sampling."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

checks = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError("thermal spectator regression")
    checks += 1


def compare(p, A, f, r, t):
    """Compare oriented ratio atoms, excluding unit ratio and zero powers."""
    z = sum(x**(2*f+r+t) for x in p)
    single, double = defaultdict(F), defaultdict(F)
    states = range(len(p))
    for i, j in product(states, repeat=2):
        if p[i] and p[j] and p[i] != p[j]:
            single[p[j]/p[i]] += A[i][j]**2*p[i]**t*p[j]**r/z
    for i, k, j, l in product(states, repeat=4):
        x, y = p[i]*p[k], p[j]*p[l]
        if not x or not y or x == y:
            continue
        d = A[i][j]*p[k]**f*(k == l) - A[k][l]*p[i]**f*(i == j)
        if d:
            double[y/x] += d**2*x**t*y**r/(2*z*z)
    for ratio in set(single) | set(double):
        check(single[ratio] == double[ratio])
    return double


def widening(n):
    # Single energies 0,2,5 in log(2) units. Two copies permit 4 -> 5
    # by changing both indices, while D changes only one. Multiplicity n
    # at 2 creates n^2 spurious initial states for the unit gap.
    E = [0]+[2]*n+[5]
    p = [F(1, 2**e) for e in E]
    E2 = [x+y for x, y in product(E, repeat=2)]
    check(all(e+1 not in E for e in E))
    bad = [e for e in E2 if e+1 in set(E2)]
    check(bad == [4]*(n*n))
    L = 8
    w = sum(F(1, 2**(L*e)) for e in bad)/sum(x**L for x in p)**2
    check(w == (n*F(1, 4)**L/sum(x**L for x in p))**2)
    mark = [[F(i+2*j+1, 7) for j in range(len(p))] for i in range(len(p))]
    check(compare(p, mark, 1, 1, 5).get(F(1, 2), 0) == 0)
    return w


if __name__ == "__main__":
    rng = Random(29)
    for p in [[F(1), F(1, 2), F(3, 8)], [F(1), F(1, 3), F(1, 3), F(0)],
              [F(1), F(2, 3), F(4, 9), F(8, 27)]]:
        for _ in range(8):
            A = [[F(rng.randrange(-6, 7), rng.randrange(1, 8)) for _ in p] for _ in p]
            for f, r, t in [(1, 1, 5), (2, 3, 9), (1, 5, 1)]:
                compare(p, A, f, r, t)
    weights = [widening(n) for n in (1, 4, 12)]
    check(0 < weights[0] < weights[1] < weights[2])
    print(f"PASS {checks} exact thermal spectator checks")
