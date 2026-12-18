"""Exact finite arithmetic controls; no Lean/Agda or analytic proof."""
from collections import defaultdict
from math import isqrt, prod
from sympy import factorint, isprime, primerange


def integer_log(p, x):
    k, v = 0, 1
    while v*p <= x:
        k, v = k+1, v*p
    return k


def main():
    limit = 256
    factors = [factorint(n) if n >= 2 else {} for n in range(limit+1)]
    primes = set(primerange(limit+1))
    proper = {n: (int(next(iter(f))), int(next(iter(f.values()))))
              for n, f in enumerate(factors) if len(f) == 1 and n not in primes}
    # Independent enumeration by base and exponent; no duplicate owners.
    independent = {}
    for p in primes:
        k, n = 2, p*p
        while n <= limit:
            assert n not in independent
            independent[n] = p, k
            k, n = k+1, n*p
    assert proper == independent
    fibre_cases = count_cases = residual_cases = 0
    for q in range(1, 33):
        for a in range(q):
            grouped = defaultdict(list)
            count = 0
            for x in range(limit+1):
                if x % q == a:
                    if x in proper:
                        p, k = proper[x]
                        grouped[p].append(k)
                    if x >= 2 and isprime(x):
                        count += 1
                assert count == sum(p <= x and p % q == a for p in primes)
                count_cases += 1
                if x < 1:
                    continue
                value = 1
                for p, ks in grouped.items():
                    assert p <= isqrt(x)
                    assert len(ks) == len(set(ks))
                    assert all(2 <= k <= integer_log(p, x) for k in ks)
                    assert p**len(ks) <= x
                    value *= p**len(ks)
                    fibre_cases += 1
                assert value == prod(p for n, (p, k) in proper.items()
                                     if n <= x and n % q == a)
                assert value <= x**isqrt(x)
                residual_cases += 1
    assert 9 in proper and proper[9] == (3, 2)
    assert not any(p <= 9 and p % 8 == 1 for p in primes)
    print(f'PASS count={count_cases} residual={residual_cases} fibres={fibre_cases} support={len(proper)}')


if __name__ == '__main__':
    main()
