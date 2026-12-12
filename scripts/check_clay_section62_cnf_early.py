#!/usr/bin/env python3
"""Adversarial finite CNF control: same truth, genuinely different work.
Exact Boolean enumeration; not a Lean kernel proof or TM lower bound.
"""
from itertools import product
import json

def lit_eval(l, x):
    i, sign = l
    return x[i] if sign else not x[i]

def clause_full(c, x):
    v = False
    cost = 0
    for l in c:
        b = lit_eval(l, x)
        v = v or b
        cost += 1
    return v, cost

def cnf_full(phi, x):
    v = True
    cost = 0
    for c in phi:
        b, n = clause_full(c, x)
        v = v and b
        cost += n + 1
    return v, cost

def clause_early(c, x):
    for n, l in enumerate(c, 1):
        if lit_eval(l, x):
            return True, n
    return False, len(c)

def cnf_early(phi, x):
    cost = 0
    for c in phi:
        b, n = clause_early(c, x)
        cost += n + 1
        if not b:
            return False, cost
    return True, cost

def main():
    formulas = checks = saved = strictly_saved = first_hit = first_reject = 0
    for n in range(5):
        literals = [(i, s) for i in range(n) for s in (False, True)]
        clauses = [()] + [(l,) for l in literals]
        clauses += [(a, b) for a in literals for b in literals]
        forms = [(), ((),)] + [(c,) for c in clauses]
        forms += [(a, b) for a in clauses for b in clauses]
        for phi in forms:
            formulas += 1
            for x in product((False, True), repeat=n):
                f, full = cnf_full(phi, x)
                e, early = cnf_early(phi, x)
                assert f == e, (n, phi, x)
                assert 0 <= early <= full, (n, phi, x, early, full)
                assert full == len(phi) + sum(map(len, phi))
                if any(c and lit_eval(c[0], x) for c in phi):
                    first_hit += 1
                if phi and not clause_full(phi[0], x)[0]:
                    first_reject += 1
                saved += full - early
                strictly_saved += early < full
                checks += 1
    assert strictly_saved > 0 and saved > 0 and first_hit > 0 and first_reject > 0
    print(json.dumps(dict(
        status="PASS", CNF_formulas=formulas, assignment_checks=checks,
        assignments_with_strict_savings=strictly_saved,
        total_saved_visits=saved, first_hit_cases=first_hit,
        first_reject_cases=first_reject, native_kernel="NOT_RUN"
    ), sort_keys=True))

if __name__ == "__main__":
    main()
