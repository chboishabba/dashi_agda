#!/usr/bin/env python3
"""Exact synthetic completions of Getenet et al. Table 2, DOI 10.1080/01587919.2026.2669288.
No individual records, empirical joint count, or authorization for release.
"""
from itertools import combinations
from math import comb

M = (101, 126, 146, 100, 115, 26, 15)
N, D = 584, 45
E = list(combinations(range(7), 2))

def compatible_counts(pairs):
    assert len(pairs) == len(E) and min(pairs) >= 0 and sum(pairs) == D
    degree = [sum(v for edge, v in zip(E, pairs) if i in edge)
              for i in range(7)]
    single = [m-d for m,d in zip(M, degree)]
    assert min(single) >= 0
    assert sum(single) == N-D
    assert tuple(s+d for s,d in zip(single, degree)) == M
    return single

def main():
    # Interior compatible table: all 21 coordinates positive, all singleton
    # counts remain nonnegative after any unit transfer between coordinates.
    base = [2] * len(E)
    base[0] += 3
    compatible_counts(base)
    collisions = 0
    for i,j in combinations(range(len(E)), 2):
        alt = base.copy()
        alt[i] += 1
        alt[j] -= 1
        compatible_counts(alt)
        assert {k for k in range(len(E)) if base[k] != alt[k]} == {i,j}
        collisions += 1
    assert collisions == comb(21,2) == 210
    # A deterministic adaptive direct-count policy taking fewer than 20
    # distinct queries on the base transcript omits two coordinates.
    # Their transfer alternative gives the identical transcript by induction.
    # Conversely 20 direct values and the known total identify the last.
    for omitted in range(len(E)):
        assert D-sum(v for i,v in enumerate(base) if i != omitted) == base[omitted]
    # Every value in each pair's interval is feasible independently:
    # put the remaining double counts in a disjoint high-capacity pair.
    feasible_values = 0
    for i,(a,b) in enumerate(E):
        upper = min(D,M[a],M[b])
        j = next(j for j,(u,v) in enumerate(E)
                 if u < 5 and v < 5 and u not in (a,b) and v not in (a,b))
        for k in range(upper+1):
            pairs = [0]*len(E)
            pairs[i],pairs[j] = k,D-k
            compatible_counts(pairs)
            assert pairs[i] == k
            feasible_values += 1
        print((a,b), 'sharp interval', (0,upper))
    assert feasible_values == 691
    print('PASS:', collisions, 'two-coordinate collision witnesses;', feasible_values,
          'pair/value witnesses; 21 last-coordinate reconstruction checks')
    print('Direct-count query worst-case: one for a declared pair, 20 for all pairs.')
if __name__ == '__main__':
    main()
