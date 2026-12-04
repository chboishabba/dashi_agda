#!/usr/bin/env python3
"""Public path-graph consumer replay using the existing 369 cylinder donor.
No periodic FFT, physical dynamics, or cryptographic task is asserted.
"""
from fractions import Fraction as F
import check_hyperfabric_27_729_19683_refinement as G


def advance(values):
    """Literal public linear operator 3I-L, on the original path graph."""
    reads = 0

    def get(point):
        nonlocal reads
        reads += 1
        return values[point]

    out = {p: 3*get(p)-G.laplace(get, p) for p in values}
    return out, reads


def project(values, keep, total):
    reads = 0

    def get(point):
        nonlocal reads
        reads += 1
        return values[point]

    f = G.average_last(get, keep, total)
    result = {p: f(p) for p in G.sites(keep)}
    return result, reads


def replay(keep, depth, stages):
    fine = {p: G.field(p) for p in G.sites(depth)}
    coarse, acquisition = project(fine, keep, depth)
    assert acquisition == 3**depth
    fine_reads = coarse_reads = checks = 0
    for _ in range(stages):
        fine, n = advance(fine)
        coarse, m = advance(coarse)
        observed, acquisition_check = project(fine, keep, depth)
        assert acquisition_check == 3**depth
        assert coarse == observed
        assert n == 3**depth + 8*depth*3**(depth-1)
        assert m == 3**keep + 8*keep*3**(keep-1)
        fine_reads += n
        coarse_reads += m
        checks += len(coarse)
    print(f'PASS {3**depth} -> {3**keep}: {checks} output equalities; '
          f'initial projection {acquisition} reads; '
          f'{stages} steps {fine_reads} fine vs {coarse_reads} coarse reads')
    return checks


def main():
    checks = sum(replay(k, d, 3) for k, d in ((3,6),(6,9),(3,9)))
    # The linear cylinder observer does not preserve squared mass of a
    # general field. The discarded alternating tail has mean zero.
    for keep, depth in ((3,6),(6,9)):
        fine = {p: p[-1] for p in G.sites(depth)}
        coarse, _ = project(fine, keep, depth)
        assert all(x == 0 for x in coarse.values())
        assert sum(v*v for v in fine.values()) == 2*3**(depth-1)
        # A structured cylinder is different: the entire tail is known
        # by construction, so its acquisition need not visit the fine grid.
        src = {p: F(2*p[0]-p[1]+p[-1]**2) for p in G.sites(keep)}
        lift = G.pullback(src.__getitem__, keep)
        assert all(G.average_last(lift, keep, depth)(p) == src[p]
                   for p in G.sites(keep))
    print(f'PASS {checks} exact multistage output equalities; '
          'linear vs squared-mass negative controls and cylinder lift passed')
    print('BOUNDARY: fine input acquisition, verification replay and bit costs separate; '
          'linear consumer only, not a full Born law or arbitrary state reduction.')


if __name__ == '__main__':
    main()
