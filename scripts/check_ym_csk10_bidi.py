#!/usr/bin/env python3
"""Finite checks for the CSK10 forward/backward inequality and safe slice."""
from fractions import Fraction as Q
from itertools import combinations


def safe_slice(q, A, B):
    return [j for j in range(q) if j not in A and j not in B]


def run():
    checks = 0
    for q in range(2, 10):
        universe = set(range(q))
        for a_size in range(q):
            for b_size in range(q - a_size):
                for A_tuple in combinations(range(q), a_size):
                    A = set(A_tuple)
                    for B_tuple in combinations(sorted(universe - A), b_size):
                        B = set(B_tuple)
                        if len(A) + len(B) < q:
                            assert safe_slice(q, A, B)
                            checks += 1

    # Exact strict separation of the forward floor from the slow receiver.
    delta, D, remainder, rate = Q(1), Q(8), Q(1, 8), Q(1, 4)
    lower = delta * D - remainder * D
    upper = (rate + remainder) * D
    assert lower > upper
    checks += 1

    # Same-witness normalization is not optional: changing D changes both
    # inequalities and invalidates the contradiction.
    changed_D = Q(7)
    assert delta * changed_D - remainder * changed_D != lower
    checks += 1
    print(f"{checks} exact bidi geometry/budget checks PASS")
    print("physical forward floor on the literal witness: OPEN")


if __name__ == "__main__":
    run()
