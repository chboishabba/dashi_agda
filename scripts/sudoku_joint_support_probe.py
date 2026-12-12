#!/usr/bin/env python3
"""Independent exact-cover support-inclusion and reverse reopening control."""
from itertools import permutations, product
from random import Random
N=4
rows=list(permutations(range(N)))
boards=[b for b in product(rows,repeat=N) if all(len({b[r][c] for r in range(N)})==N for c in range(N)) and all(len({b[r][c] for r in range(br,br+2) for c in range(bc,bc+2)})==N for br in (0,2) for bc in (0,2))]
assert len(boards)==288
inc=[{r*N+c,16+r*N+d,32+c*N+d,48+((r//2)*2+c//2)*N+d} for r,c,d in product(range(N),repeat=3)]
fibres=[{i for i,a in enumerate(inc) if q in a} for q in range(64)]
solutions=[{(r*N+c)*N+b[r][c] for r,c in product(range(N),repeat=2)} for b in boards]
rng=Random(369)
productive=removed=feasible=infeasible=0
for seed in range(1024):
    base=solutions[seed%288]
    allowed={i for i in range(64) if rng.randrange(100)<(45+seed%45)}
    if seed%2==0: allowed|=base
    expected=[s for s in solutions if s<=allowed]
    feasible+=bool(expected);infeasible+=not expected
    live=allowed.copy()
    changed=True
    while changed:
        changed=False
        for q,F in enumerate(fibres):
            U=live&F
            if not U: continue
            shared=set.intersection(*(inc[i] for i in U))
            for p in shared-{q}:
                bad=(live&fibres[p])-F
                if bad:
                    assert not any(bad&s for s in expected)
                    before=live.copy();live-=bad
                    destinations=set.union(*(inc[i] for i in bad))
                    reopened=set.union(*(inc[i] for p0 in destinations for i in before&fibres[p0]))
                    for q0,F0 in enumerate(fibres):
                        U0=before&F0
                        if U0 and any(U0<=fibres[p0] for p0 in destinations): assert q0 in reopened
                    changed=True;removed+=len(bad)
    assert [s for s in solutions if s<=live]==expected
    productive+=live!=allowed
print(f'cases=1024 feasible={feasible} infeasible={infeasible} productive={productive} removed={removed}; completion sets and reverse reopening preserved')
