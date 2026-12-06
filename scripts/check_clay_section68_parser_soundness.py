#!/usr/bin/env python3
"""Bounded original typed unary CNF parser soundness; not native Lean."""
from itertools import product
import json

def encode_literal(lit):
    index, polarity = lit
    return [True, polarity] + [True] * (index + 1) + [False]

def encode_clause(clause):
    return sum((encode_literal(lit) for lit in clause), []) + [False]

def encode_cnf(formula):
    return sum((encode_clause(clause) for clause in formula), []) + [False]

def read_unary(fuel, bits):
    if fuel == 0 or not bits: return None
    if not bits[0]: return (0, bits[1:])
    rest = read_unary(fuel - 1, bits[1:])
    return None if rest is None else (rest[0] + 1, rest[1])

def decode_literal(n, fuel, bits):
    if len(bits) < 2 or not bits[0]: return None
    result = read_unary(fuel, bits[2:])
    if result is None: return None
    count, tail = result
    if not (0 < count and count - 1 < n): return None
    return ((count - 1, bits[1]), tail)

def decode_clause_fuel(n, fuel, bits):
    if fuel == 0 or not bits: return None
    if not bits[0]: return ((), bits[1:])
    result = decode_literal(n, fuel, bits)
    if result is None: return None
    literal, tail = result
    remainder = decode_clause_fuel(n, fuel - 1, tail)
    if remainder is None: return None
    clause_tail, suffix = remainder
    return ((literal,) + clause_tail, suffix)

def decode_cnf_fuel(n, fuel, bits):
    if fuel == 0 or not bits: return None
    if bits == [False]: return ()
    result = decode_clause_fuel(n, fuel, bits)
    if result is None: return None
    clause, tail = result
    remainder = decode_cnf_fuel(n, fuel - 1, tail)
    if remainder is None: return None
    return (clause,) + remainder

def decode_cnf(n, bits):
    return decode_cnf_fuel(n, len(bits) + n + 2, bits)

def run():
    canonical_cases = assignment_cases = raw_cases = accepted = rejected = 0
    for n in range(5):
        literals = list(product(range(n), (False, True)))
        clauses = [()] + [(l,) for l in literals]
        clauses += [(a, b) for a in literals for b in literals]
        formulas = [(), ((),)] + [(c,) for c in clauses]
        formulas += [(a, b) for a in clauses for b in clauses]
        for formula in formulas:
            bits = encode_cnf(formula)
            assert decode_cnf(n, bits) == formula, (n, formula)
            assert len(bits) == 1 + sum(1 + sum(i + 4 for i, _ in clause)
                                        for clause in formula)
            canonical_cases += 1
            for assignment in product((False, True), repeat=n):
                assert decode_cnf(n, bits) == formula
                assignment_cases += 1
        for length in range(17):
            for bits in product((False, True), repeat=length):
                raw_cases += 1
                b = list(bits)
                result = decode_cnf(n, b)
                if result is None: rejected += 1
                else:
                    accepted += 1
                    assert encode_cnf(result) == b, (n, b, result)
    assert accepted and rejected and canonical_cases and assignment_cases
    print(json.dumps({"status": "PASS", "canonical_formulas": canonical_cases,
        "assignment_cases": assignment_cases, "raw_bitstreams": raw_cases,
        "accepted": accepted, "rejected": rejected, "max_bitstream_length": 16,
        "native_lean": "NOT_RUN"}, sort_keys=True))

if __name__ == "__main__":
    run()
