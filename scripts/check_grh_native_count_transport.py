"""Finite controls of the public count recurrence and strict interval cut.
No Lean/Agda execution, GRH proof, or cryptographic performance claim.
"""
from bisect import bisect_right
from fractions import Fraction
from sympy import isprime, primerange


def main():
    limit = 96
    primes = tuple(map(int, primerange(limit + 1)))
    prime_set = set(primes)
    count_cases = interval_cases = bound_cases = 0
    for q in range(1, 25):
        for a in range(2*q):
            selected = tuple(p for p in primes if p % q == a % q)
            counts = [0]
            for n in range(1, limit+1):
                counts.append(counts[-1] + int(bool(isprime(n)) and n % q == a % q))
            for x in range(limit+1):
                assert counts[x] == bisect_right(selected, x)
                assert (counts[x] > 0) == any(p <= x for p in selected)
                count_cases += 1
            for lo in range(limit+1):
                for hi in range(limit+1):
                    first = bisect_right(selected, lo)
                    witness = first < len(selected) and selected[first] <= hi
                    assert (counts[lo] < counts[hi]) == witness
                    interval_cases += 1
            for p in selected:
                for b in (Fraction(p), Fraction(2*p+1, 2), Fraction(p+1)):
                    for x in (p-1, p, p+1):
                        if p < b <= x+1:
                            assert p <= x and counts[min(x, limit)] > 0
                        bound_cases += 1
    assert 2 in prime_set and 3 in prime_set
    assert not any(9 >= p and p % 8 == 1 for p in primes)
    assert not any(11 < p <= 12 for p in primes)  # a prime at lo is not a witness
    print(f'PASS counts={count_cases} intervals={interval_cases} strict_bound_controls={bound_cases}')


if __name__ == '__main__':
    main()
