"""Exact public qutrit-permutation and abstract cost tests; no decoder."""
from itertools import product


def run(trace, x):
    for gate in trace:
        x = (x + gate) % 3
    return x


def main():
    checks = 0
    traces = [t for n in range(6) for t in product(range(3), repeat=n)]
    for t in traces:
        inv = tuple((-g) % 3 for g in reversed(t))
        for x in range(3):
            assert run(inv, run(t, x)) == x
            checks += 1
            for k in range(4):
                padded = t + (1, 2) * k
                assert run(padded, x) == run(t, x)
                assert len(padded) == len(t) + 2 * k
                checks += 2
        for c in product(range(1, 4), repeat=3):
            # Translate each abstract label into a supplied sequence of costs.
            expanded = [1 for g in t for _ in range(c[g])]
            assert sum(expanded) == sum(c[g] for g in t)
            assert sum(expanded) <= max(c) * len(t)
            checks += 2
    for x, y, z, a, b in product(range(5), repeat=5):
        if x <= y + a and y <= z + b:
            assert x <= z + a + b
            checks += 1
    print(f"PASS {checks} exact assertions; {len(traces)} public traces")


if __name__ == '__main__':
    main()
