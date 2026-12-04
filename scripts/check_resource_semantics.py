"""Exact public toy trace and accounting tests; no factoring or decoding."""
from itertools import product


def replay(trace, x):
    for op in trace:
        x = (x + op) % 3
    return x


def main():
    checks = 0
    traces = [t for n in range(5) for t in product(range(3), repeat=n)]
    for t in traces:
        for x in range(3):
            assert replay(t + (0,), x) == replay(t, x)
            assert len(t + (0,)) == len(t) + 1
            checks += 2
        for split in range(len(t) + 1):
            for x in range(3):
                assert replay(t, x) == replay(t[split:], replay(t[:split], x))
                checks += 1
    for b, a, overhead in product(range(12), repeat=3):
        assert (a + overhead <= b) == (a <= b and overhead <= b - a)
        checks += 1
    for x in range(-20, 21):
        assert (x == 0) == (x*x == 0)
        checks += 1
    print(f'PASS {checks} exact assertions')


if __name__ == '__main__':
    main()
