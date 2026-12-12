#!/usr/bin/env python3
"""Exact synthetic audit cube; never a participant history or action authorization."""
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import re
import sys

AXES = 'xyz'
ORDERS = tuple(permutations(AXES))
STATES = tuple(product(range(2), repeat=4))
# State = actual choice, recorded choice, historical action, returned action.
def step(s, axis):
    a, r, h, v = s
    if axis == 'x':
        r = a
    elif axis == 'y':
        h = int(h or r)
    elif axis == 'z':
        v = h
    else:
        raise ValueError(axis)
    return a, r, h, v

def replay(s, word):
    for axis in word:
        s = step(s, axis)
    return s

def read(s, word):
    return replay(s, word)[1:]

def profile(s):
    return tuple(read(s, word) for word in ORDERS)

def decode(e):
    c, stale, initial = e
    fresh = int(c or initial)
    return ((c, fresh, fresh), (c, fresh, initial),
            (c, stale, stale), (c, stale, stale),
            (c, fresh, initial), (c, stale, initial))

def surface_step(e, axis):
    c, stale, initial = e
    return {'x': (c, int(c or initial), initial),
            'y': (c, stale, stale), 'z': e}[axis]

def sufficient(observe, consume):
    return all([observe(s) != observe(t) or consume(s) == consume(t)
                for s in STATES for t in STATES])

assert len({profile(s) for s in STATES}) == 6
for s in STATES:
    assert decode(read(s, 'zyx')) == profile(s)
    assert all(read(s, o)[0] == s[0] for o in ORDERS)
for o, count, adequate in zip(ORDERS, [3,4,4,4,4,6], [False]*5+[True]):
    assert len({read(s, o) for s in STATES}) == count
    assert sufficient(lambda s: read(s, o), profile) == adequate
assert sufficient(lambda s: read(s, 'zyx'), profile)
assert sufficient(profile, lambda s: read(s, 'zyx'))
assert not sufficient(lambda s: read(s, 'xyz')[0], profile)
assert not sufficient(lambda s: read(s, 'zyx'), lambda s: s[1])
# All six faces of the cube on unrestricted vertex carrier.
face_counts = {a+b: sum(replay(s,a+b)!=replay(s,b+a) for s in STATES)
               for a,b in combinations(AXES,2)}
assert face_counts == {'xy':4, 'xz':0, 'yz':4}
for s in STATES:
    for axis in AXES:
        assert read(step(s, axis), 'zyx') == surface_step(read(s, 'zyx'), axis)
# Check all words up to length 7; arbitrary length follows from the induction law.
checks = 0
for n in range(8):
    for word in product(AXES, repeat=n):
        for s in STATES:
            e = read(s, 'zyx')
            for axis in word:
                e = surface_step(e, axis)
            assert e == read(replay(s, word), 'zyx')
            assert decode(e) == profile(replay(s, word))
            checks += 1
assert checks == 52480
print('PASS: 16 states, 96 endpoint paths, 6 profile classes; unique sufficient single path ZYX')
print('PASS: 1536 ordered state-pair/path sufficiency checks; face residual counts', face_counts)
print('PASS: 48 one-step descents; 52,480 state/word checks through length 7')
# Optional real-source ledger census; reflects existing author-reported statuses,
# not an independent review or a measurement of students.
if len(sys.argv) > 1:
    src = Path(sys.argv[1]).read_text()
    parts = re.findall(r'^  (\w+) : StudyPart getenetStudy$',src,re.M)
    axes = re.findall(r'^  (\w+) : CandidateAxis$',src,re.M)
    rows = re.findall(r'^partAxisAssessment (\w+) (\w+) =\s*World\.(\w+)',src,re.M)
    explicit = {(p,a):status for p,a,status in rows if p in parts and a in axes}
    counts = Counter(explicit.get((p,a),'notYetAssessed') for p,a in product(parts,axes))
    assert (len(parts),len(axes),len(explicit)) == (15,7,16)
    assert counts == {'sourceReportedPendingReview':15,'unmeasuredForQuestion':1,'notYetAssessed':89}
    print('PASS: actual declared source ledger census', dict(counts))
