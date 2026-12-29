"""Exact restrictions of bit-PHP with a learned negative binary clause.
No proof-search or native kernel claim.  Bit numbering is zero-based internally.
"""
from itertools import combinations, product
from collections import Counter
import json


def bitphp(l):
    h = 1 << l
    return {tuple((i*l+k+1)*(-1 if t>>k&1 else 1)
                  for i in (a,b) for k in range(l))
            for a,b in combinations(range(h+1),2) for t in range(h)}


def restriction(l, u, v):
    """Force distinct bits u,v true; leave an exact (l-2)-bit PHP."""
    assert l >= 3 and 0 <= u < v < ((1<<l)+1)*l
    h = 1 << l
    pinned = {}
    for j in (u,v):
        p,k = divmod(j,l)
        pinned[p] = pinned.get(p,0) | (1<<k)
    used = set(); chosen = {}
    for p,m in pinned.items():
        t = next(t for t in range(h) if t&m == m and t not in used)
        chosen[p] = t; used.add(t)
    # Reserve one of four low-two-bit classes disjoint from these labels.
    c = next(c for c in range(4) if all(t%4 != c for t in used))
    outside = [t for t in range(h) if t%4 != c and t not in used]
    other = [p for p in range(h+1) if p not in chosen]
    for p,t in zip(other,outside): chosen[p] = t
    live = [p for p in range(h+1) if p not in chosen]
    assert len(live) == h//4+1 and len(set(chosen.values())) == len(chosen)
    pin = {p*l+k+1:(t>>k)&1 for p,t in chosen.items() for k in range(l)}
    pin.update({p*l+k+1:(c>>k)&1 for p in live for k in range(2)})
    ren = {p*l+k+1:i*(l-2)+k-1 for i,p in enumerate(live) for k in range(2,l)}
    assert pin[u+1] == pin[v+1] == 1
    return pin,ren


def restrict_clause(C,pin,ren):
    if any(abs(a) in pin and pin[abs(a)] == int(a>0) for a in C): return None
    return tuple((1 if a>0 else -1)*ren[abs(a)] for a in C if abs(a) not in pin)


def campaign():
    S=Counter(); rows=[]
    for l in (3,4,5):
        F=bitphp(l); G=bitphp(l-2); n=((1<<l)+1)*l
        # All pair positions for l=3, then representatives of every bit pair
        # in the same or different pigeons by permutation symmetry.
        pairs=list(combinations(range(n),2)) if l==3 else list(combinations(range(l),2))+list(product(range(l),range(l,2*l)))
        for u,v in pairs:
            pin,ren=restriction(l,u,v)
            R={r for C in F if (r:=restrict_clause(C,pin,ren)) is not None}
            assert R==G
            assert restrict_clause((-u-1,-v-1),pin,ren)==()
            S['restrictions']+=1; S['source_clauses_scanned']+=len(F)
        rows.append(dict(l=l,pairs=len(pairs),source_clauses=len(F),restricted_clauses=len(G)))
    return dict(status='PASS',stats=dict(S),rows=rows)


if __name__=='__main__': print(json.dumps(campaign(),indent=2))
