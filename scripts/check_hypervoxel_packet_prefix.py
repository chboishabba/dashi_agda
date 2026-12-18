#!/usr/bin/env python3
"""Demanded native rank-one address prefixes of an exact affine coset packet.
Digits low/mid/high are the original F3 codes 0/1/2, not signed SSP trits.
Requires a completed Packet or ResidualPacket from the existing checker.
"""
from itertools import product
import numpy as np
from check_affine_schreier_packet import Packet, ResidualPacket, explicit, inverse


def restrict_fibre(base, B, point, free, i, digit):
    column = B[:, i]
    rhs = (digit - base[i] - point @ column) % 3
    coeff = free @ column % 3
    pivots = np.flatnonzero(coeff)
    if not len(pivots):
        return (point, free) if rhs == 0 else None
    j = int(pivots[0]); inv = int(coeff[j])
    p = (point + rhs * inv * free[j]) % 3
    keep = np.arange(len(free)) != j
    F = (free[keep] - (coeff[keep] * inv)[:, None] * free[j]) % 3
    return p, F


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
            for base, point, free in self.cache[prefix[:i]]:
                self.constraint_checks += 1
                entry = restrict_fibre(base, self.B, point, free, i, prefix[i])
                if entry is not None:
                    out.append((base, *entry))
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

# Persistent geometry is independent of the current generating words.
def canonical_geometry(packet):
    n = packet.n
    rows = packet.basis.rows
    B = np.asarray([r for _, r, _ in rows], dtype=np.int64).reshape(-1, n).copy()
    pivots = [p for p, _, _ in rows]
    for j in range(len(B)-1, -1, -1):
        B[:j] = (B[:j] - B[:j, pivots[j], None] * B[j]) % 3
    result = {}
    for base, _ in packet.cosets.values():
        b = np.asarray(base, dtype=np.int64).copy() % 3
        for p, row in zip(pivots, B):
            b = (b - b[p] * row) % 3
        key = (n, len(B), B.tobytes(), b.tobytes())
        assert key not in result
        result[key] = (b, B)
    assert len(result) * 3**len(B) == packet.size
    return result


class CosetPrefixCache:
    def __init__(self, base, basis):
        self.base = base
        self.B = basis
        k = len(basis)
        self.nodes = {(): (np.zeros(k, dtype=np.int64), np.eye(k, dtype=np.int64))}

    def slice(self, prefix):
        start = len(prefix)
        while prefix[:start] not in self.nodes:
            start -= 1
        checks = 0
        for i in range(start, len(prefix)):
            old = self.nodes[prefix[:i]]
            if old is None:
                return None, checks
            checks += 1
            point, free = old
            out = restrict_fibre(self.base, self.B, point, free, i, prefix[i])
            self.nodes[prefix[:i+1]] = out
        return self.nodes[prefix], checks


class PersistentPrefixReceiver:
    """A live completed packet plus reusable geometry-only address caches.

    Exact canonical coset identity is the reuse key; neither an unchanged
    count nor a representative's generator word is sufficient. A changed
    basis that spans the same space canonicalizes to the same key.
    Retired geometry is kept for later reuse; only live keys contribute.
    The caller must treat installed completed packet objects as immutable.
    """
    def __init__(self, packet):
        self.pool = {}
        self.live = {}
        self.epoch = 0
        self.constraint_checks = 0
        self.packet = packet
        self.install(packet)

    def install(self, packet):
        if packet.n != self.packet.n:
            raise ValueError('changed address chart requires a new receiver')
        geometry = canonical_geometry(packet)
        old = set(self.live)
        new = set(geometry)
        reused = new & self.pool.keys()
        created = new - self.pool.keys()
        staged = {k: CosetPrefixCache(*geometry[k]) for k in created}
        self.pool.update(staged)
        self.live = {k: self.pool[k] for k in geometry}
        self.packet = packet
        self.epoch += 1
        return dict(retained=len(old & new), retired=len(old-new),
                    added=len(new-old), reused=len(reused), created=len(created))

    def acquire_update(self, inputs, cap=10000, kind=ResidualPacket):
        # Acquire before installing: an exhausted search does not publish
        # a partial geometry, nor silently label the previous epoch current.
        packet = kind(self.packet.n, inputs, cap=cap)
        return self.install(packet)

    def slices(self, prefix):
        prefix = tuple(prefix)
        if len(prefix) > self.packet.n or any(t not in (0, 1, 2) for t in prefix):
            raise ValueError('invalid native ternary address')
        for cache in self.live.values():
            entry, checks = cache.slice(prefix)
            self.constraint_checks += checks
            if entry is not None:
                yield cache, entry

    def count(self, prefix):
        return sum(3**len(free) for _, (_, free) in self.slices(prefix))

    def reopen(self, prefix):
        prefix = tuple(prefix)
        for cache, (point, _) in self.slices(prefix):
            x = (cache.base + point @ cache.B) % 3
            assert tuple(x[:len(prefix)]) == prefix
            # Never reuse a previous epoch's word. Current packet must
            # supply and replay a current source witness for this point.
            word = self.packet.witness(x)
            assert word is not None
            return tuple(x), word
        return None


def test_persistent():
    from check_affine_schreier_packet import replay, BudgetExceeded
    rng = np.random.default_rng(20261214)
    n = 2; I = np.eye(n, dtype=np.int64); z = np.zeros(n, dtype=np.int64)
    queries = positive = empty = updates = 0
    def compare(receiver, gs):
        nonlocal queries, positive, empty
        expected = explicit(n, gs)
        fresh = PrefixReceiver(receiver.packet)
        for depth in range(n+1):
            for p in product(range(3), repeat=depth):
                matches = {x for x in expected if x[:depth] == p}
                assert receiver.count(p) == fresh.count(p) == len(matches)
                got = receiver.reopen(p)
                if matches:
                    assert got is not None and got[0] in matches
                    assert tuple(replay(receiver.packet.generators, got[1], z)) == got[0]
                    positive += 1
                else:
                    assert got is None
                    empty += 1
                queries += 1
    for _ in range(120):
        gs = []
        for j in range(3):
            while True:
                A = rng.integers(0,3,(n,n))
                try: inverse(A); break
                except ValueError: pass
            gs.append((A,rng.integers(0,3,n)))
        receiver = PersistentPrefixReceiver(ResidualPacket(n,gs[:2]))
        compare(receiver,gs[:2])
        for inv in (gs, gs[::-1], gs[1:], gs[:2]):
            receiver.acquire_update(inv)
            updates += 1
            compare(receiver,inv)
    # Same geometry, different source genealogy and basis order.
    gs = [(I,I[0]),(I,I[1])]
    receiver = PersistentPrefixReceiver(ResidualPacket(n,gs))
    target = tuple(I[0]); old_word = receiver.reopen(target)[1]
    before = receiver.constraint_checks
    change = receiver.acquire_update(gs[::-1])
    assert change['retained'] == 1 and change['created'] == 0
    assert tuple(replay(receiver.packet.generators,old_word,z)) != target
    assert receiver.reopen(target)[0] == target and receiver.constraint_checks == before
    # Same orbit with different coset decompositions: safe cold rebuild.
    A = np.diag([1,2]).astype(np.int64)
    gs = [(A,I[0])]
    receiver = PersistentPrefixReceiver(ResidualPacket(n,gs))
    assert len(receiver.live) == 3
    compare(receiver,gs)
    enlarged = gs+[(I,2*I[0]%3)]  # g squared, already generated
    assert explicit(n,gs) == explicit(n,enlarged)
    delta = receiver.acquire_update(enlarged)
    assert delta['retired']==3 and delta['created']==1
    compare(receiver,enlarged)
    assert receiver.acquire_update(gs)['reused']==3
    compare(receiver,gs)
    print('PASS persistent',updates,'random updates;',queries,'prefix comparisons;',positive,'current witnesses;',empty,'empty prefixes',flush=True)
    n = 96; I = np.eye(n,dtype=np.int64); A = I.copy(); A[48,48]=2
    base = [(I,I[i]) for i in range(48)]
    two = base+[(A,I[48])]
    receiver = PersistentPrefixReceiver(ResidualPacket(n,base,cap=1))
    p = (2,)*48; targets=[p+(t,)+(0,)*47 for t in range(3)]
    for t in targets: receiver.count(t)
    cold_checks = receiver.constraint_checks
    before = receiver.constraint_checks
    delta = receiver.acquire_update(two,cap=2)
    assert delta['retained']==1 and delta['created']==1
    assert [receiver.count(t) for t in targets]==[1,1,0]
    insertion = receiver.constraint_checks-before
    cold = PersistentPrefixReceiver(receiver.packet)
    assert [cold.count(t) for t in targets]==[1,1,0]
    assert cold.constraint_checks==cold_checks+insertion
    assert receiver.reopen(targets[1])[0]==targets[1]
    before = receiver.constraint_checks
    assert receiver.acquire_update(base,cap=1)['retired']==1
    assert [receiver.count(t) for t in targets]==[1,0,0]
    assert receiver.reopen(targets[0])[0]==targets[0]
    assert receiver.reopen(targets[1]) is None
    assert receiver.constraint_checks==before
    before = receiver.constraint_checks
    assert receiver.acquire_update(two,cap=2)['reused']==2
    assert [receiver.count(t) for t in targets]==[1,1,0]
    assert receiver.reopen(targets[1])[0]==targets[1]
    assert receiver.constraint_checks==before
    epoch=receiver.epoch; keys=set(receiver.live)
    try: receiver.acquire_update(two,cap=1)
    except BudgetExceeded: pass
    else: raise AssertionError('incomplete update accepted')
    assert receiver.epoch==epoch and set(receiver.live)==keys
    assert receiver.count(())==2*3**48
    print('PASS 96-trit update: initial',cold_checks,'checks; insert',insertion,'new checks vs',cold.constraint_checks,'cold; delete/reinsert 0; budget refusal',flush=True)


if __name__ == '__main__':
    main()
    test_persistent()
