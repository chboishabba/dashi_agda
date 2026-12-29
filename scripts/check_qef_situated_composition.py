#!/usr/bin/env python3
"""DASHI finite differentiated relay controls; not QEF source admission.
No actual cultural permissions, cryptographic proof or external authority.
"""
from itertools import product


def merge_inherited(parents):
    out = {}
    for parent in parents:
        for key, value in parent.items():
            if key in out and out[key] != value:
                raise ValueError('incompatible shared source: ' + key)
            out[key] = value
    return out


def admits(left, right, child, scope, grants, face, invitations):
    """All policy evidence is supplied by this finite fixture, never inferred."""
    try:
        expected = merge_inherited((left, right))
    except ValueError:
        return False
    return (child == expected and all(invitations)
            and ('left', scope) in grants and ('right', scope) in grants
            and face)


def main():
    ids = ('a', 'shared', 'b')
    rows = [dict((k, v) for k, v in zip(ids, values) if v is not None)
            for values in product((None, 0, 1), repeat=len(ids))]
    pairs = candidates = compatible = 0
    for left, right in product(rows, repeat=2):
        pairs += 1
        oracle = []
        for child in rows:
            candidates += 1
            if (all(child.get(k) == v for p in (left, right) for k, v in p.items())
                    and all(k in left or k in right for k in child)):
                oracle.append(child)
        try:
            result = merge_inherited((left, right))
        except ValueError:
            assert not oracle
        else:
            compatible += 1
            assert oracle == [result] == [merge_inherited((right, left))]
    left = {'a': 0, 'shared': 1}
    right = {'b': 1, 'shared': 1}
    child = merge_inherited((left, right))
    grant_keys = tuple(product(('left', 'right'), ('research', 'publication')))
    policies = 0
    for mask in product((False, True), repeat=4):
        grants = {k for k, allowed in zip(grant_keys, mask) if allowed}
        for scope, face, a, b in product(('research', 'publication'), (False, True), (False, True), (False, True)):
            result = admits(left, right, child, scope, grants, face, (a, b))
            expected = mask[grant_keys.index(('left', scope))] and mask[grant_keys.index(('right', scope))] and face and a and b
            assert result == expected
            policies += 1
    grants = set(grant_keys)
    assert not admits(left, right, {**child, 'invented': 1}, 'research', grants, True, (True, True))
    assert not admits(left, right, {'shared': 1}, 'research', grants, True, (True, True))
    assert not admits(left, {**right, 'shared': 0}, child, 'research', grants, True, (True, True))
    assert admits(left, right, child, 'research', {('left','research'), ('right','research')}, True, (True, True))
    assert not admits(left, right, child, 'publication', {('left','research'), ('right','research')}, True, (True, True))
    print(f'PASS {pairs} source pairs; {candidates} candidate unions; {compatible} compatible; {policies} scoped admission cases; 5 controls')

if __name__ == '__main__':
    main()
