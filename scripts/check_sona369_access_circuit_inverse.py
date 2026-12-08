"""Independent finite inverse audit and optional actual schematic geometry replay.
Cultural and reconstruction ownership inherited from check_sona369_rabbit_roundtrip.
This is not source-image digitization or a proof of historical interpretation.
"""
from collections import defaultdict
from itertools import product, combinations
from math import comb
import argparse

def access(s): return tuple(x == 1 for x in s)
def mask(s): return tuple(x == -1 for x in s)
def circuits(s): return 1 + sum(mask(s))
def decode(a, m):
    return tuple(1 if x else -1 if y else 0 for x, y in zip(a,m))

def main(geometry=False):
    fibres=defaultdict(set)
    states=list(product((-1,0,1),repeat=4))
    for s in states:
        assert decode(access(s),mask(s)) == s
        fibres[access(s),circuits(s)].add(s)
    for a in product((False,True),repeat=4):
        eligible=[i for i,x in enumerate(a) if not x]
        for k in range(5):
            expected={decode(a,tuple(i in z for i in range(4)))
                      for z in combinations(eligible,k)}
            assert fibres[a,k+1] == expected
            assert len(expected) == (comb(len(eligible),k) if k<=len(eligible) else 0)
        assert fibres[a,1] == {decode(a,(False,)*4)}
    assert sum(bool(v) for v in fibres.values()) == 48
    assert max(map(len,fibres.values())) == 6
    print("PASS 81 roundtrips, 80 inverse fibres, 48 nonempty, 16 unique monolinear, max fibre 6")
    if geometry:
        import check_sona369_rabbit_roundtrip as g
        sites=((30,40),(20,30),(30,20),(40,30))
        good=('vertical','horizontal','vertical','horizontal')
        bad=('horizontal','vertical','horizontal','vertical')
        for s in states:
            # Existing polygonal owner orders geometric sites B,E,C,D.
            local=(s[0],s[3],s[1],s[2])
            lines=g.base
            for i,t in enumerate(local):
                if t: lines=g.edit(lines,sites[i],good[i] if t==1 else bad[i])
            assert g.access(lines)==access(s)
            assert g.strand_count(lines)==circuits(s)
        print("PASS 81 independently traced schematic geometries")

if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--geometry",action="store_true")
    main(parser.parse_args().geometry)
