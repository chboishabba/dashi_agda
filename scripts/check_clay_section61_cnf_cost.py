#!/usr/bin/env python3
"""Exact finite CNF semantics and visit-cost checks. Not Lean/kernel verification."""
from itertools import product
import json

def eval_literal(l, x):
    i, positive = l
    return x[i] if positive else not x[i]

def eval_clause(c, x):
    return any(eval_literal(l, x) for l in c)

def eval_cnf(phi, x):
    return all(eval_clause(c, x) for c in phi)

def counted_clause(c, x):
    val = False
    visits = 0
    for lit in c:
        lit_truth = eval_literal(lit, x)
        val = val or lit_truth
        visits += 1
    return val, visits

def counted_cnf(phi, x):
    val = True
    visits = 0
    for clause in phi:
        v, count = counted_clause(clause, x)
        clause_truth = v
        val = val and clause_truth
        visits += count + 1
    return val, visits

def main():
    checked = 0
    cnfs = 0
    for n in range(0, 5):
        lits = [(i, sign) for i in range(n) for sign in (False, True)]
        clauses = [()] + [(l,) for l in lits]
        clauses += [(a, b) for a in lits for b in lits]
        formulas = [(), ((),)]
        formulas += [(c,) for c in clauses]
        formulas += [(c, clauses[1 + (i % max(1, len(clauses)-1))])
                     for i, c in enumerate(clauses)] if n else []
        for phi in formulas:
            cnfs += 1
            expected_count = len(phi) + sum(map(len, phi))
            for x in product((False, True), repeat=n):
                truth, actual_count = counted_cnf(phi, x)
                assert truth == eval_cnf(phi, x), (n, phi, x)
                assert actual_count == expected_count, (n, phi, x)
                checked += 1
    print(json.dumps({"status": "PASS", "CNF_formulas": cnfs,
        "assignment_evaluations": checked,
        "meaning": "syntax-level Boolean truth and full-traversal visit budget",
        "native_kernel": "NOT_RUN"}, sort_keys=True))

if __name__ == '__main__':
    main()
