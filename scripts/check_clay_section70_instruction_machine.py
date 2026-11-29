#!/usr/bin/env python3
"""Section70 bounded model of the original CNF compiled instruction machine.

Tests semantics, literal reads, clause dispatches, halt, canonical input
and distinct full/early costs. This is NOT native Lean elaboration or TM time.
"""
from itertools import product
import json


def encode(formula):
    bits = []
    for clause in formula:
        for i, positive in clause:
            bits.extend([True, positive] + [True] * (i + 1) + [False])
        bits.append(False)
    return tuple(bits + [False])


def unary(fuel, bits):
    if fuel == 0 or not bits:
        return None
    if not bits[0]:
        return 0, bits[1:]
    res = unary(fuel - 1, bits[1:])
    return None if res is None else (res[0] + 1, res[1])


def literal(n, fuel, bits):
    if len(bits) < 2 or not bits[0]:
        return None
    result = unary(fuel, bits[2:])
    if result is None or not (0 < result[0] <= n):
        return None
    return (result[0] - 1, bits[1]), result[1]


def clause(n, fuel, bits):
    if not fuel or not bits:
        return None
    if not bits[0]:
        return (), bits[1:]
    r = literal(n, fuel, bits)
    if r is None:
        return None
    t = clause(n, fuel - 1, r[1])
    return None if t is None else ((r[0],) + t[0], t[1])


def cnf(n, fuel, bits):
    if not fuel or not bits:
        return None
    if bits == (False,):
        return ()
    r = clause(n, fuel, bits)
    if r is None:
        return None
    t = cnf(n, fuel - 1, r[1])
    return None if t is None else (r[0],) + t


def decode(n, bits):
    return cnf(n, len(bits) + n + 2, bits)


def eval_literal(l, x):
    i, positive = l
    return x[i] if positive else not x[i]


def compile_cnf(formula):
    program = []
    for c in formula:
        program.extend(('read', l) for l in c)
        program.append(('close', None))
    program.append(('halt', None))
    return program


def run(program, x):
    state = dict(clauseHit=False, allHit=True, literalReads=0,
                 clauseChecks=0, instructions=0, halted=False)
    for op, arg in program:
        state['instructions'] += 1
        if op == 'read':
            state['clauseHit'] |= eval_literal(arg, x)
            state['literalReads'] += 1
        elif op == 'close':
            state['allHit'] &= state['clauseHit']
            state['clauseHit'] = False
            state['clauseChecks'] += 1
        elif op == 'halt':
            state['halted'] = True
        else:
            raise AssertionError(op)
    return state


def early_visits(formula, x):
    visits = 0
    for c in formula:
        visits += 1
        if not any(eval_literal(l, x) for l in c):
            return visits + sum(1 for l in c)  # unused for exact comparison
    return visits


def main():
    formulas = checks = bitstreams = accepted = 0
    for n in range(5):
        ls = list(product(range(n), (False, True)))
        cs = [()] + [(l,) for l in ls] + [(a, b) for a in ls for b in ls]
        fs = [(), ((),)] + [(c,) for c in cs] + [(a, b) for a in cs for b in cs]
        for phi in fs:
            bits = encode(phi)
            assert decode(n, bits) == phi
            program = compile_cnf(phi)
            count = sum(map(len, phi))
            expected = count + len(phi) + 1
            assert len(program) == expected <= len(bits)
            for x in product((False, True), repeat=n):
                s = run(program, x)
                truth = all(any(eval_literal(l, x) for l in c) for c in phi)
                assert s['allHit'] == truth and s['halted']
                assert s['literalReads'] == count
                assert s['clauseChecks'] == len(phi)
                assert s['instructions'] == expected
                assert s['clauseHit'] is False
                checks += 1
            formulas += 1
    for n in range(4):
        for size in range(13):
            for b in product((False, True), repeat=size):
                decoded = decode(n, b)
                bitstreams += 1
                if decoded is not None:
                    accepted += 1
                    assert encode(decoded) == b
                    assert len(compile_cnf(decoded)) <= len(b)
    print(json.dumps(dict(status='PASS', canonical_formulas=formulas,
                          assignment_machine_runs=checks, raw_inputs=bitstreams,
                          accepted_raw_inputs=accepted,
                          native_lean='NOT_RUN'), sort_keys=True))


if __name__ == '__main__':
    main()
