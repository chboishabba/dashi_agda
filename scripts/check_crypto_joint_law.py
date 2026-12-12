"""Exact finite joint-law controls; no cryptographic instance or search."""
from itertools import product, permutations
from fractions import Fraction


def main():
    a, b = (3, 1, 1, 3), (1, 3, 3, 1)
    def margins(w):
        return (w[0] + w[1], w[2] + w[3], w[0] + w[2], w[1] + w[3])
    assert margins(a) == margins(b) == (4, 4, 4, 4)
    assert all(a) and all(b)
    assert Fraction(a[0] + a[3], sum(a)) == Fraction(3, 4)
    assert Fraction(b[0] + b[3], sum(b)) == Fraction(1, 4)
    checks = 4
    for weights in product(range(1, 5), repeat=4):
        for p in permutations(range(4)):
            target = [0] * 4
            for i, j in enumerate(p):
                target[j] = weights[i]
            assert sum(target) == sum(weights)
            checks += 1
            for mask in range(16):
                source_mass = sum(weights[i] for i in range(4) if mask >> i & 1)
                target_mass = sum(target[p[i]] for i in range(4) if mask >> i & 1)
                assert source_mass == target_mass
                assert Fraction(source_mass, sum(weights)) == Fraction(target_mass, sum(target))
                checks += 2
    print(f'PASS {checks} exact assertions')


if __name__ == '__main__':
    main()
