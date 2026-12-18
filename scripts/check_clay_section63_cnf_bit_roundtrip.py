#!/usr/bin/env python3
"""Exact Section63 original CNF unary code roundtrip control.

Not a Lean kernel check; checks original source syntax, bit cost and
truth preservation for explicit bounded families.
"""
from itertools import product
import json

def encode_literal(i, positive):
    return [1, int(positive)] + [1] * (i + 1) + [0]

def encode_clause(clause):
    return sum((encode_literal(i, positive) for i, positive in clause), []) + [0]

def encode_cnf(formula):
    return sum((encode_clause(clause) for clause in formula), []) + [0]

def decode(stream):
    j, out = 0, []
    while True:
        if j >= len(stream):
            raise ValueError("unterminated formula")
        if stream[j] == 0:
            j += 1
            if j == len(stream):
                return out
            out.append([])
            continue
        literals = []
        while j < len(stream) and stream[j] == 1:
            j += 1
            if j >= len(stream):
                raise ValueError("missing sign")
            positive = bool(stream[j])
            j += 1
            start = j
            while j < len(stream) and stream[j] == 1:
                j += 1
            if j == start or j >= len(stream) or stream[j] != 0:
                raise ValueError("invalid unary index")
            literals.append((j - start - 1, positive))
            j += 1
        out.append(literals)
        if j == len(stream):
            raise ValueError("missing CNF terminator")
        j += 1
        if j == len(stream):
            return out

def eval_cnf(formula, assignment):
    return all(any(assignment[i] if positive else not assignment[i]
                   for i, positive in clause) for clause in formula)

def main():
    tested = total_bits = formulas = 0
    for n in range(5):
        literals = list(product(range(n), (False, True)))
        clauses = [()] + [(l,) for l in literals]
        clauses += [(a, b) for a in literals for b in literals]
        candidates = [(), ((),)]
        candidates += [(c,) for c in clauses]
        candidates += [(c, d) for c in clauses for d in clauses]
        for formula in candidates:
            formulas += 1
            bits = encode_cnf(formula)
            expected = 1 + sum(1 + sum(i + 4 for i, _ in c) for c in formula)
            assert len(bits) == expected
            assert len(bits) <= 1 + len(formula) + (n+3) * sum(map(len, formula))
            recovered = decode(bits)
            assert recovered == [list(c) for c in formula]
            for x in product((False, True), repeat=n):
                assert eval_cnf(formula, x) == eval_cnf(recovered, x)
                tested += 1
            total_bits += len(bits)
    result = {"status": "PASS", "formulas": formulas,
              "assignment_checks": tested,
              "total_encoded_bits": total_bits,
              "native_kernel": "NOT_RUN"}
    print(json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
