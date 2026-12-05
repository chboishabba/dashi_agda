"""Public arithmetic controls, not a GRH proof or kernel acceptance."""
from math import isqrt
from sympy import isprime, primerange


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def run():
    cases = 0
    for q in range(1, 25):
        for a in range(q):
            count = 0
            latest = None
            for x in range(129):
                if trial_prime(x) and x % q == a:
                    count += 1
                    latest = x
                expected = [int(p) for p in primerange(2, x + 1) if p % q == a]
                assert count == len(expected)
                assert (count != 0) == (latest is not None)
                if latest is not None:
                    assert 2 <= latest <= x and isprime(latest)
                    assert latest % q == a and latest == expected[-1]
                cases += 1
    # Positive Mangoldt mass is not by itself a positive prime count.
    assert not [p for p in primerange(2, 10) if p % 8 == 1]
    assert 9 == 3**2 and isprime(3) and 9 % 8 == 1
    print(f"PASS {cases} public count/witness cases; prime-power control PASS")


if __name__ == "__main__":
    run()
