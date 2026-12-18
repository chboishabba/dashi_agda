#!/usr/bin/env python3
"""Exact finite policy-fibre broker and acquisition/verification separation.
Supplied complete worlds only; no cryptographic or source QEF admission claim.
"""
from itertools import product
from check_qef_selective_reopening import partitions, sufficient


def acquire(policy, demand, ready, cap=None):
    """Complete-fibre certificates; cutoff retains partial observations but
    cannot authorize success or certify refusal for an unexamined fibre."""
    groups = {}
    for i, p in enumerate(policy):
        groups.setdefault(p, []).append(i)
    receipts, visits = {}, 0
    for p, ids in groups.items():
        seen = []
        for i in ids:
            if cap is not None and visits >= cap:
                break
            visits += 1
            seen.append(i)
        if len(seen) != len(ids):
            receipts[p] = ('unknown', tuple(seen))
        elif all(ready[i] and demand[i] == demand[ids[0]] for i in ids):
            receipts[p] = ('answer', demand[ids[0]], tuple(ids))
        else:
            receipts[p] = ('blocked', tuple(ids))
    return receipts, visits


def public(policy, receipts):
    return tuple(('answer', receipts[p][1]) if receipts[p][0] == 'answer'
                 else ('unavailable',) for p in policy)


def main():
    plans = comparisons = cutoffs = 0
    for p,d in product(partitions(4), repeat=2):
        for ready in product((False, True), repeat=4):
            cert, work = acquire(p,d,ready)
            out = public(p,cert)
            assert work == 4 and sufficient(p,out)
            for mask in product((False,True),repeat=4):
                candidate = tuple(('answer',d[i]) if mask[i] else ('unavailable',) for i in range(4))
                if sufficient(p,candidate) and all(not mask[i] or ready[i] for i in range(4)):
                    assert all(not mask[i] or out[i]==candidate[i] for i in range(4))
                comparisons += 1
            for cap in range(5):
                partial, charged = acquire(p,d,ready,cap)
                released = public(p,partial)
                assert charged <= cap and sufficient(p,released)
                assert all(r[0]!='answer' or r==o for r,o in zip(released,out))
                assert all(v[0]=='unknown' or v==cert[k] for k,v in partial.items())
                cutoffs += 1
            plans += 1
    # Global demand fails, but one complete authorized fibre can answer.
    p=(0,0,1,1);d=(0,0,0,1);ready=(True,)*4
    assert not sufficient(p,d)
    assert public(p,acquire(p,d,ready)[0]) == (('answer',0),)*2+(('unavailable',),)*2
    # Any Boolean truth table F is a finite test of the succinct SAT reduction.
    # D(t,a)=t AND F(a), with t=0 as the known baseline.
    sat_controls=0
    for table in product((0,1),repeat=8):
        demand=tuple(t*f for t in (0,1) for f in table)
        policy=(0,)*len(demand)
        assert sufficient(policy,demand) == (not any(table))
        sat_controls+=1
    print(f'PASS {plans} fibre inventories; {comparisons} optional candidate responses; {cutoffs} capped acquisitions; {sat_controls} Boolean reduction controls')


if __name__=='__main__':main()
