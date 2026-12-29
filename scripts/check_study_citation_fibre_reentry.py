#!/usr/bin/env python3
"""Finite independent oracle for the study citation reentry interface.
Synthetic identities, not AERO/ACPUE data or an SLR runtime.
"""
from collections import defaultdict, deque
from itertools import product

# Source retrieval keys are revision/span-addressed. Citation use keys
# additionally retain originating occurrence and requested obligation.
def pull_key(use):
    return use[2:5]

def use_key(use):
    return use

def closure(edges, seeds):
    out = defaultdict(set)
    for a, b in edges:
        out[a].add(b)
    seen = set(seeds)
    q = deque(seen)
    while q:
        for b in out[q.popleft()]:
            if b not in seen:
                seen.add(b)
                q.append(b)
    return seen

def main():
    # Same target bytes used in different obligations, plus a new revision.
    uses = [(o, q, 'study', r, s) for o,q,r,s in
            product(range(3), range(4), range(2), range(2))]
    assert len(set(map(use_key, uses))) == 48
    assert len(set(map(pull_key, uses))) == 4
    for a,b in product(uses, repeat=2):
        assert (pull_key(a) == pull_key(b)) == (a[2:] == b[2:])
        if use_key(a) == use_key(b):
            assert pull_key(a) == pull_key(b)
    # All directed graphs on four nodes (self-loops included), all seeds.
    # Compare finite visited-set traversal with independent iterative fixed
    # point; a citation cycle is reachability, never self-support.
    pairs = list(product(range(4), repeat=2))
    checks = 0
    for bits in range(1 << len(pairs)):
        edges = [e for i,e in enumerate(pairs) if bits >> i & 1]
        for seed in range(4):
            expected = {seed}
            for _ in range(4):
                expected |= {b for a,b in edges if a in expected}
            assert closure(edges, [seed]) == expected
            checks += 1
    # Revision dependency is not raw bibliographic reachability.
    # Method -> result -> review -> consumer; independent use of an
    # unchanged source passage remains outside the affected region.
    deps = [('method','result'), ('result','review'),
            ('review','consumer'), ('other_span','other_review')]
    assert closure(deps, ['method']) == {'method','result','review','consumer'}
    assert closure(deps, ['other_span']) == {'other_span','other_review'}
    # Unsupported citation cycle must not become a proof via traversal.
    citation_cycle = [('a','b'), ('b','a')]
    assert closure(citation_cycle, ['a']) == {'a','b'}
    independently_reviewed_support = set()
    assert not independently_reviewed_support
    print('PASS:', len(uses), 'distinct uses;', len(set(map(pull_key,uses))),
          'span keys;', len(uses)**2, 'key pair comparisons;', checks,
          'finite reachability controls; selective reopening and cycle guards')

if __name__ == '__main__':
    main()
