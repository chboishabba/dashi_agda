#!/usr/bin/env python3
"""Synthetic trace synchronization controls; not an Agda or empirical receipt."""
from itertools import product

B = (0, 1)

def edge(mask, a, b):
    return bool(mask & (1 << (2*a+b)))

def main():
    # Two local systems, two named steps, common initial/terminal overlap.
    # A local witness is its intermediate bit. Equal endpoints do not
    # establish agreement of those witnesses at the intermediate step.
    total = independent = joint = false_positive = 0
    for la, lb, ra, rb in product(range(16), repeat=4):
        left = {m for m in B if edge(la,0,m) and edge(lb,m,1)}
        right = {m for m in B if edge(ra,0,m) and edge(rb,m,1)}
        both = bool(left and right)
        sync = bool(left & right)
        brute = any(edge(la,0,m) and edge(ra,0,m) and
                    edge(lb,m,1) and edge(rb,m,1) for m in B)
        assert sync == brute
        assert not sync or both
        total += 1
        independent += both
        joint += sync
        false_positive += both and not sync
    assert false_positive > 0
    assert independent == joint + false_positive
    print(f'PASS {total} relation quadruples; {independent} independent local paths; {joint} synchronized; {false_positive} false positives')
    # Same compatible local moves but independently supplied joint gates.
    # Gate at step 1 or 2 must not be dropped by trace composition.
    for local1, local2, allowed1, allowed2, gate1, gate2 in product(B, repeat=6):
        lifted = bool(local1 and allowed1 and gate1 and local2 and allowed2 and gate2)
        assert lifted == all((local1,local2,allowed1,allowed2,gate1,gate2))
        assert not lifted or (gate1 and gate2)
    print('PASS 64 two-step local/permission/joint-gate configurations')

if __name__ == '__main__':
    main()
