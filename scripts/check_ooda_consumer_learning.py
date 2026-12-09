from itertools import product, combinations

STATES = tuple(product((False, True), repeat=2))  # blocked, colour
PROBES = tuple(dict(zip(STATES, bits)) for bits in product((False, True), repeat=4))
LIVE = [frozenset(s) for k in range(1, 5) for s in combinations(STATES, k)]

def consumer(s): return s[0]
def conflicts(s): return sum(consumer(a) != consumer(b) for a, b in combinations(s, 2))
def refine(s, probe, observed): return frozenset(x for x in s if probe[x] == observed)

def run():
    counts = dict(partition=0, repair=0, update=0, controls=0)
    for live in LIVE:
        for probe in PROBES:
            parts = [refine(live, probe, bit) for bit in (False, True)]
            assert parts[0].isdisjoint(parts[1]) and parts[0] | parts[1] == live
            counts['partition'] += 1
            sufficient = all(conflicts(part) == 0 for part in parts)
            separates = all(probe[a] != probe[b] for a, b in combinations(live, 2) if consumer(a) != consumer(b))
            assert sufficient == separates
            counts['repair'] += 1
            for truth in live:
                after = refine(live, probe, probe[truth])
                assert truth in after and after <= live and conflicts(after) <= conflicts(live)
                counts['update'] += 1
    colour = {s:s[1] for s in STATES}; clearance = {s:s[0] for s in STATES}; full = frozenset(STATES)
    for bit in (False, True):
        a, b = refine(full, colour, bit), refine(full, clearance, bit)
        assert len(a) == len(b) == 2 and conflicts(a) == 1 and conflicts(b) == 0
        counts['controls'] += 1
    return counts

if __name__ == '__main__': print(run())
