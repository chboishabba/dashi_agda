"""Public three-state and two-coordinate linear-algebra controls."""
from itertools import product, permutations
from fractions import Fraction


def run(t, x):
    return (x + sum(t)) % 3


def main():
    checks = 0
    # Minimum word length in the existing C3 permutation libraries.
    for n in range(8):
        for t in product(range(3), repeat=n):
            r = run(t, 0)
            assert (0 if r == 0 else 1) <= n
            checks += 1
            for x in range(3):
                assert run(t, x) == run((r,), x)
                checks += 1
        for t in product((1,), repeat=n):
            assert run(t, 0) <= n
            checks += 1
    for r in range(3):
        a = () if r == 0 else (r,)
        b = (1,) * r
        assert len(a) == (0 if r == 0 else 1)
        assert len(b) == r
        assert all(run(a, x) == run(b, x) for x in range(3))
        checks += 3
    # No permutation of two coefficients can turn a one-point support
    # into a two-point support. Unnormalized real Hadamard test.
    for a in range(-8, 9):
        if a == 0:
            continue
        for x in [(a, 0), (0, a)]:
            y = (x[0] + x[1], x[0] - x[1])
            assert all(y)
            checks += 1
            for p in permutations(range(2)):
                z = tuple(x[i] for i in p)
                assert sum(v != 0 for v in z) == 1
                assert z != y
                checks += 2
            assert Fraction(y[0] ** 2, sum(v*v for v in y)) == Fraction(1, 2)
            checks += 1
    print(f'PASS {checks} exact assertions')


if __name__ == '__main__':
    main()
