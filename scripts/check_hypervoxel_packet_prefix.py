#!/usr/bin/env python3
"""Demanded native rank-one address prefixes of an exact affine coset packet.
Digits low/mid/high are the original F3 codes 0/1/2, not signed SSP trits.
Requires a completed Packet or ResidualPacket from the existing checker.
"""
from itertools import product
import numpy as np
from check_affine_schreier_packet import Packet, ResidualPacket, explicit, inverse


class PrefixReceiver:
    def __init__(self, packet):
        self.packet = packet
        self.B = np.asarray(packet.basis.vectors, dtype=np.int64).reshape(-1, packet.n)
        k = len(self.B)
        # Each original disjoint coset retains a coefficient point and free basis.
        self.cache = {(): [(b, np.zeros(k, dtype=np.int64), np.eye(k, dtype=np.int64))
                           for b, _ in packet.cosets.values()]}
        self.constraint_checks = 0

    def fibres(self, prefix):
        prefix = tuple(prefix)
        if len(prefix) > self.packet.n or any(t not in (0, 1, 2) for t in prefix):
            raise ValueError('invalid native ternary address')
        # Reopen only the missing suffix of the requested address.
        start = len(prefix)
        while prefix[:start] not in self.cache:
            start -= 1
        for i in range(start, len(prefix)):
            out = []
            column = self.B[:, i]
            for base, point, free in self.cache[prefix[:i]]:
                self.constraint_checks += 1
                rhs = (prefix[i] - base[i] - point @ column) % 3
                coeff = free @ column % 3
                pivots = np.flatnonzero(coeff)
                if not len(pivots):
                    if rhs == 0:
                        out.append((base, point, free))
                    continue
                j = int(pivots[0]); inv = int(coeff[j])
                p = (point + rhs * inv * free[j]) % 3
                keep = np.arange(len(free)) != j
                F = (free[keep] - (coeff[keep] * inv)[:, None] * free[j]) % 3
                out.append((base, p, F))
            self.cache[prefix[:i+1]] = out
        return self.cache[prefix]

    def count(self, prefix):
        return sum(3 ** len(free) for _, _, free in self.fibres(prefix))

    def reopen(self, prefix):
        prefix = tuple(prefix)
        fibres = self.fibres(prefix)
        if not fibres:
            return None
        b, p, _ = fibres[0]
        x = (b + p @ self.B) % 3
        assert tuple(x[:len(prefix)]) == prefix
        word = self.packet.witness(x)
        assert word is not None
        return tuple(x), word


def main():
    rng = np.random.default_rng(369)
    one = [(np.array([[a]]), np.array([b])) for a,b in product((1,2),range(3))]
    cases = [(1, list(gs)) for gs in product(one, repeat=2)]
    for _ in range(250):
        gs = []
        for j in range(3):
            while True:
                A = rng.integers(0,3,(2,2))
                try: inverse(A); break
                except ValueError: pass
            gs.append((A, rng.integers(0,3,2)))
        cases.append((2,gs))
    queries = reopened = absent = partitions = 0
    for n, gs in cases:
        expected = explicit(n, gs)
        for kind in (Packet, ResidualPacket):
            receiver = PrefixReceiver(kind(n, gs))
            for depth in range(n+1):
                for p in product(range(3), repeat=depth):
                    matches = {x for x in expected if x[:depth] == p}
                    assert receiver.count(p) == len(matches)
                    w = receiver.reopen(p)
                    if matches:
                        assert w is not None and w[0] in matches
                        reopened += 1
                    else:
                        assert w is None
                        absent += 1
                    if depth < n:
                        assert receiver.count(p) == sum(receiver.count(p+(t,)) for t in range(3))
                        partitions += 1
                    queries += 1
    print('PASS',len(cases),'groups;',queries,'prefix queries;',reopened,'actual reopens;',absent,'empty prefixes;',partitions,'child partitions')
    n = 96; I = np.eye(n,dtype=np.int64)
    A = I.copy(); A[48,48] = 2
    gs = [(I,I[i]) for i in range(48)] + [(A,I[48])]
    receiver = PrefixReceiver(ResidualPacket(n,gs,cap=2))
    assert receiver.count(()) == 2*3**48
    p = (2,)*48
    assert receiver.count(p) == 2
    assert [receiver.count(p+(t,)) for t in range(3)] == [1,1,0]
    target = p+(1,)+(0,)*47
    assert receiver.reopen(target)[0] == target
    assert receiver.reopen(p+(2,)) is None
    before = receiver.constraint_checks
    assert receiver.count(p) == 2 and receiver.reopen(target)[0] == target
    assert receiver.constraint_checks == before
    assert len(receiver.cache) == 99
    print('PASS 96-coordinate packet;',receiver.count(()),'points;',len(receiver.cache),'cached prefixes;',before,'coset constraints; 0 repeated checks')


if __name__ == '__main__':
    main()
