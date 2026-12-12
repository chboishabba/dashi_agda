#!/usr/bin/env python3
"""Authored obligation incidence and candidate planning policy; no participant data."""
from itertools import combinations, permutations
from functools import lru_cache
from pathlib import Path
import re
import sys

AXES = ('socialEquityAndInclusion', 'epistemicAgencyAndPublicGovernance',
        'environmentalLifecycleAndCircularity', 'economicTCOAndProcurement',
        'infrastructureOpennessAndInteroperability', 'institutionalDurabilityAndMonitoring',
        'intergenerationalOptionPreservation')
# Readback of canonical matrix blob f177d1d63afd05f2e5432ff47bfb89463a9249d0.
EXPECTED = (33, 35, 67, 41, 7, 29, 114)
rows = EXPECTED
if len(sys.argv) > 1:
    text = Path(sys.argv[1]).read_text()
    matches = re.findall(r'^\w+ConstraintRow =\s*principle-constraint-row\s+Principles\.\w+\s+\([^)]*\)\s+\(([^)]*)\)', text, re.M)
    rows = tuple(sum(1 << i for i, name in enumerate(AXES)
                     if re.search(r'\b'+name+r'\b', m)) for m in matches)
    assert rows == EXPECTED

def join(selection):
    m = 0
    for i, row in enumerate(rows):
        if selection >> i & 1:
            m |= row
    return m

unions = tuple(join(s) for s in range(128))
assert len(set(unions)) == 24
assert all(not any(u == row and not (s >> i & 1)
                   for s, u in enumerate(unions)) for i, row in enumerate(rows))
assert [(i+1,j+1) for i,j in combinations(range(7),2)
        if rows[i] | rows[j] == 127] == [(6,7)]

# Register a pending review question only; never discharge evidence debt.
def enabled(mask):
    return tuple(i for i in range(7) if mask >> i & 1)

def request(mask, action):
    assert action in enabled(mask)
    return mask & ~(1 << action)

@lru_cache(None)
def language(mask):
    return frozenset([()] + [(a,) + w for a in enabled(mask)
                             for w in language(request(mask,a))])

# The complete finite carrier, not just initial seven rows.
for m in range(128):
    actions = enabled(m)
    direct = frozenset(w for n in range(len(actions)+1) for w in permutations(actions,n))
    assert language(m) == direct
for m in range(128):
    for n in range(128):
        assert (language(m) == language(n)) == (m == n)

reachable = [(i,m) for i,row in enumerate(rows) for m in range(128) if m & row == m]
classes = {m for i,m in reachable}
assert len(reachable) == 68 and len(classes) == 39
assert sum(len(enabled(m)) for m in classes) == 85
assert sum(len(enabled(m)) for i,m in reachable) == 116
for i,m in reachable:
    for j,n in reachable:
        assert (language(m) == language(n)) == (m == n)
# Present output constant: all common admissible traces agree. P4/P7 differ
# in the actual candidate constraints, including different one-step traces.
assert (6,) in language(rows[6]) - language(rows[3])
assert (3,) in language(rows[3]) - language(rows[6])
# Same progress count on all common traces does not imply language equality.
same_count_pairs = [(i,j) for i,j in combinations(range(7),2)
                    if rows[i].bit_count() == rows[j].bit_count()]
assert len(same_count_pairs) == 7
common_checks = 0
for i,j in same_count_pairs:
    assert language(rows[i]) != language(rows[j])
    for w in language(rows[i]) & language(rows[j]):
        a,b = rows[i],rows[j]
        for act in w:
            a,b = request(a,act),request(b,act)
        assert a.bit_count() == b.bit_count()
        common_checks += 1
print('PASS 128 joins -> 24 classes; seven irredundant generators; P6+P7 sole two-row full cover')
print('PASS 128 complete trace languages; 16,384 language equivalence pairs; 4,624 tagged-state pairs')
print('PASS 68 tagged planning states -> 39 reachable future classes; 85 quotient transitions')
print('PASS',common_checks,'equal-count common traces across',len(same_count_pairs),'distinct initial pairs')
