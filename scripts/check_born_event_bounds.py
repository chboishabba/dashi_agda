"""Public finite amplitude tables; exact event-law checks, no recovery."""
from fractions import Fraction
from itertools import product


def main():
    checks = 0
    for coeffs in product(range(-2, 3), repeat=6):
        rows = [coeffs[i:i+2] for i in range(0, 6, 2)]
        weights = [sum(c*c for c in row) for row in rows]
        total = sum(weights)
        for row, weight in zip(rows, weights):
            assert weight >= 0
            assert (weight == 0) == all(c == 0 for c in row)
            checks += 2
        if total == 0:
            assert all(w == 0 for w in weights)
            checks += 1
            continue
        p = [Fraction(w, total) for w in weights]
        assert sum(p) == 1
        checks += 1
        for event in range(8):
            mass = sum((p[k] for k in range(3) if event >> k & 1), Fraction())
            other = sum((p[k] for k in range(3) if not (event >> k & 1)), Fraction())
            assert 0 <= mass <= 1
            assert mass + other == 1
            checks += 2
    print(f'PASS {checks} exact assertions')


if __name__ == '__main__':
    main()
