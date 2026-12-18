"""N02 source-grounded relational regression; synthetic controls explicitly separated."""
from itertools import product
from collections import Counter

H, D, O = 'Tshipinda', 'Kawa', 'Calala'
# Evidence only, paraphrased from Gerdes 2007 p11. No claim that Calala was absent.
EVENTS = (
    ('ownership', (O,D)),
    ('hunt', (H,D)),
    ('capture', (H,'goat')),
    ('meat-sharing', (H,O)),
    ('bones-received', (D,)),
    ('request', (H,D)),
    ('refusal', (D,H)),
    ('suggest-substitute', (D,H,O)),
)
POINTS = {'centre': H, 'left': D}

def pair_projections(worlds):
    return tuple(Counter((w[i],w[j]) for w in worlds) for i,j in ((0,1),(1,2),(2,0)))

def main():
    assert set(POINTS.values()) == {H,D} and O not in POINTS.values()
    assert EVENTS.index(('request',(H,D))) < EVENTS.index(('refusal',(D,H)))
    assert EVENTS.index(('meat-sharing',(H,O))) < EVENTS.index(('request',(H,D)))
    # Same unordered event multiset does not recover temporal order.
    changed = list(EVENTS); changed[5],changed[6] = changed[6],changed[5]
    assert Counter(EVENTS)==Counter(changed)
    assert changed.index(('refusal',(D,H))) < changed.index(('request',(H,D)))
    # Same attested actual history: owner's participation (not stated),
    # willingness under alternative allocation, and success of substitute hunt
    # are independently unspecified in this finite epistemic completion model.
    completions=list(product((False,True),repeat=3))
    for i in range(3): assert {w[i] for w in completions}=={False,True}
    # Synthetic three-party episode marginals: each bit is participation in
    # a toy joint episode. No cultural/normative or actual-history inference.
    even=[w for w in completions if sum(w)%2==0]
    odd=[w for w in completions if sum(w)%2==1]
    assert pair_projections(even)==pair_projections(odd)
    assert (True,True,True) not in even and (True,True,True) in odd
    assert all(len(p)==4 and set(p.values())=={1} for p in pair_projections(even))
    print('source annotation: 2 named points / 3 narrative participants; unaligned role retained')
    print('temporal multiset collision: PASS')
    print('epistemic completions:',len(completions),'three unspecified propositions each have both values')
    print('synthetic trialectic collision: 3/3 identical pair marginals, different joint event')

if __name__=='__main__': main()
