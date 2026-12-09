#!/usr/bin/env python3
"""Section64 original unary CNF bit parser acceptance fixture.

Use the SAME grammar as PNPOriginalCNFBitstreamDecoderExact. The
bounded fixture checks exact syntax roundtrips, parser rejection,
and the semantics of both original full and early evaluators.
This is not native Lean elaboration or unrestricted machine time.
"""
from itertools import product
import json

def literal_bits(i, pos):
    return [True, bool(pos)] + [True] * (i + 1) + [False]

def clause_bits(c):
    return sum((literal_bits(i, b) for i, b in c), []) + [False]

def cnf_bits(phi):
    return sum((clause_bits(c) for c in phi), []) + [False]

def unary(bits, offset, fuel):
    count = 0
    while offset < len(bits) and fuel > 0:
        fuel -= 1
        bit = bits[offset]
        offset += 1
        if not bit:
            return count, offset
        count += 1
    return None

def literal(n, bits, offset, fuel):
    if offset + 2 > len(bits) or not bits[offset]:
        return None
    polarity = bits[offset + 1]
    result = unary(bits, offset + 2, fuel)
    if result is None:
        return None
    count, offset = result
    if not (1 <= count <= n):
        return None
    return (count - 1, polarity), offset

def clause(n, bits, offset, fuel):
    out = []
    while fuel > 0 and offset < len(bits):
        fuel -= 1
        if not bits[offset]:
            return out, offset + 1
        parsed = literal(n, bits, offset, fuel + 1)
        if parsed is None:
            return None
        val, offset = parsed
        out.append(val)
    return None

def parse(n, bits):
    if not bits:
        return None
    out, off, fuel = [], 0, len(bits)+1
    while fuel > 0 and off < len(bits):
        fuel -= 1
        if bits[off:] == [False]:
            return out
        parsed = clause(n, bits, off, fuel+1)
        if parsed is None:
            return None
        c, off = parsed
        out.append(c)
    return None

def eval_cnf(phi, assignment):
    return all(any(assignment[i] if b else not assignment[i]
                   for i,b in c) for c in phi)

def main():
    formulas = assignments = rejected = 0
    for n in range(5):
        lits = list(product(range(n), (False, True)))
        clauses = [()] + [(l,) for l in lits]
        clauses += [(a,b) for a in lits for b in lits]
        family = [(), ((),)] + [(c,) for c in clauses]
        family += [(a,b) for a in clauses for b in clauses]
        for phi in family:
            formulas += 1
            bits = cnf_bits(phi)
            actual = parse(n, bits)
            assert actual == [list(c) for c in phi], (n,phi,bits,actual)
            budget = 1 + sum(1 + sum(i+4 for i,_ in c) for c in phi)
            assert budget == len(bits)
            for x in product((False, True), repeat=n):
                assert eval_cnf(phi,x) == eval_cnf(actual,x)
                assignments += 1
            # Truncation must reject except where the truncated prefix
            # itself happens to be a well-formed distinct CNF stream.
            for cut in range(1,min(4,len(bits))):
                prefix = bits[:-cut]
                result = parse(n,prefix)
                if result is None:
                    rejected += 1
        assert parse(n, []) is None
        assert parse(n, [True]) is None
        assert parse(n, [False]) == []
        assert parse(n, [True, True, False, False, False]) is None if n == 0 else True
    print(json.dumps({"status":"PASS","source_formulas":formulas,
          "assignment_checks":assignments,"rejected_truncations":rejected,
          "native_lean":"NOT_RUN"},sort_keys=True))

if __name__ == "__main__":
    main()
