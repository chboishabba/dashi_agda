#!/usr/bin/env python3
"""Synthetic governed protocols: no recovered participant records or empirical effects."""
from itertools import product, permutations, combinations

OPS = ('observe','compare','govern','enact','return')
# 0 = negative, 1 = positive, 2 = unknown. Independent consent,
# ecological admissibility, effective access, and newly returned challenge.
CASES = list(product(range(3),range(3),range(2),range(2),range(2),range(2)))

def comparison(a,b):
    return 'unresolved' if 2 in (a,b) else ('agree' if a==b else 'disagree')

def run(case, schedule):
    child,parent,consent,eco,access,challenge=case
    observed=None; compared=None; permitted=False; acted=False; reopened=False
    for op in schedule:
        if op=='observe': observed=(child,parent)
        elif op=='compare' and observed is not None:
            compared=comparison(*observed)
        elif op=='govern' and compared is not None:
            # A toy particular intervention, not a universal consensus rule.
            permitted=compared=='agree' and observed==(1,1) and bool(consent and eco and access)
        elif op=='enact' and permitted: acted=True
        elif op=='return': reopened=bool(challenge or compared!='agree')
    return acted, compared, reopened

baseline={c:run(c,OPS) for c in CASES}
for c,(acted,compared,reopened) in baseline.items():
    a,b,consent,eco,access,challenge=c
    assert acted==bool(a==b==1 and consent and eco and access)
    assert compared==comparison(a,b)
    assert reopened==bool(challenge or compared!='agree')

assert sum(comparison(a,b)=='agree' for a,b in product(range(3),repeat=2))==2
assert sum(comparison(a,b)=='disagree' for a,b in product(range(3),repeat=2))==2
assert sum(comparison(a,b)=='unresolved' for a,b in product(range(3),repeat=2))==5

orders=list(permutations(OPS))
valid_orders=[]
for order in orders:
    if all(run(c,order)==baseline[c] for c in CASES): valid_orders.append(order)
    assert all(not run(c,order)[0] or all(c[i] for i in (2,3,4)) for c in CASES)
# Return can precede enact for this limited consumer; it does not inspect
# whether returned evidence actually contains the action.
assert len(valid_orders)==3, valid_orders
subsets=[s for n in range(len(OPS)+1) for s in combinations(OPS,n)]
valid_subsets=[s for s in subsets if all(run(c,s)==baseline[c] for c in CASES)]
assert valid_subsets==[OPS]
for op in OPS:
    sub=tuple(x for x in OPS if x!=op)
    mismatches=sum(run(c,sub)!=baseline[c] for c in CASES)
    assert mismatches>0
    print(f'omitting {op}: {mismatches}/{len(CASES)} consumer discrepancies')
print('equivalent orders for restricted consumer:',valid_orders)
print(f'PASS: {len(CASES)} contexts; {len(orders)*len(CASES)} order/context checks; {len(subsets)*len(CASES)} subset/context checks')

def returned_action(case,schedule):
    i=schedule.index('return')
    return run(case,schedule[:i])[0]
assert any(returned_action(c,valid_orders[0])!=returned_action(c,valid_orders[1]) for c in CASES)
assert [o for o in valid_orders if all(returned_action(c,o)==baseline[c][0] for c in CASES)]==[OPS]
print('PASS: adding actual action to return consumer eliminates premature return')


# Independently typed primary, mediated, adjacent channels.
parental = {}
for primary, mediated, adjacent in product(range(3), repeat=3):
    parental.setdefault((mediated, adjacent), set()).add(primary)
assert len(parental) == 9 and all(len(v) == 3 for v in parental.values())

# Stale authority negative control, not an admitted real-world action.
def refresh(s):
    actual, recorded, history = s
    return actual, actual, history

def perform(s):
    actual, recorded, history = s
    return actual, recorded, bool(history or recorded)

states = list(product(range(2), repeat=3))
differences = 0
for s in states:
    a,b = perform(refresh(s)), refresh(perform(s))
    assert a[1] == b[1]
    differences += a[2] != b[2]
assert differences == 2
assert perform(refresh((0,1,0))) == (0,0,False)
assert refresh(perform((0,1,0))) == (0,0,True)
print('PASS: 27 channel states; 9 ambiguous parental profiles; 8 authority states, 2 history discrepancies')
