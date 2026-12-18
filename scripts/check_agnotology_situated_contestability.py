#!/usr/bin/env python3
"""Finite synthetic audit of Brown reopening coordinates; not a safety classifier."""
from itertools import product
from collections import defaultdict

def main():
    bits = (False, True)
    worlds = list(product(bits, repeat=4))
    obs = lambda w: w[:3]
    q = lambda w: w[3]
    collisions = 0
    for w, v in product(worlds, repeat=2):
        if obs(w) == obs(v) and q(w) != q(v):
            collisions += 1
        assert (obs(w), q(w)) != (obs(v), q(v)) or q(w) == q(v)
    assert collisions == 16
    for table in product(bits, repeat=8):
        def chart(w):
            return table[4*w[0] + 2*w[1] + w[2]]
        assert any(chart(w) == chart(v) and q(w) != q(v)
                   for w, v in product(worlds, repeat=2))
    print("PASS: 256 ordered pairs, 16 ordered collisions, 256 Boolean postcharts")
    # Existing EpistemicReopeningState field order.
    worlds = list(product(bits, repeat=11))
    visible = lambda w: (w[2], w[3])
    residual = lambda w: (w[6], w[7], w[8])
    gate = lambda w: all(residual(w))
    coarse, refined = defaultdict(set), defaultdict(set)
    for w in worlds:
        coarse[visible(w)].add(gate(w))
        refined[(visible(w), residual(w))].add(gate(w))
    assert len(worlds) == 2048 and len(coarse) == 4
    assert all(len(s) == 2 for s in coarse.values())
    assert len(refined) == 32 and all(len(s) == 1 for s in refined.values())
    print("PASS: 2048 states, 4 ambiguous coarse fibres, 32 sufficient refined fibres")

if __name__ == "__main__":
    main()
