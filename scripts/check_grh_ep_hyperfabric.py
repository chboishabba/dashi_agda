"""Reference Hyperfabric partition weld checks; not a kernel/native acceptance."""
from dataclasses import asdict, replace
from fractions import Fraction as F
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / 'reference'))
from grh_ep_interval import (certify, certify_partition, verify, glue, restrict,
                             refine, partition_points, error_upper)
from grh_ep_receipt_lean import emit, read_receipt


def obj(rec):
    d = asdict(rec)
    d['lower'] = list(rec.lower.as_integer_ratio())
    return json.loads(json.dumps(d))


def refused(fn):
    try:
        fn()
    except (ValueError, ArithmeticError):
        return
    raise AssertionError('invalid section accepted')


def main():
    for q,a,lo,m,h in ((3,1,3,3145731,6291459), (7,-4,100,10**8,10**9),
                       (4097,1,4097,10**12,10**16), (3,1,3,4,5)):
        left = certify(q,a,lo,m,4)
        right = certify(q,a,m,h,3)
        joined = glue(left,right)
        assert verify(joined,q,a,lo,h)
        assert joined.points == partition_points(left)+partition_points(right)[1:]
        assert joined.lower == left.lower+right.lower+2*error_upper(q,m)
        assert read_receipt(obj(joined)) == joined
        src = emit(joined,q,a,lo,h)
        assert f'theorem receipt_count : {joined.count} ≤ publicCount {q} {a%q} {h}-publicCount {q} {a%q} {lo}' in src
        if joined.count:
            assert 'unconditional_enclosed_interval_count' in src
            assert f'({m}:ℝ)' in src
        assert not any(x in src for x in ('sorry','admit','native_decide','axiom '))
        assert restrict(joined,lo,m).lower == left.lower
        assert restrict(joined,m,h).lower == right.lower
        if m-lo>1:
            refined = refine(joined,(lo+1,))
            assert refined.lower >= joined.lower
        for bad in (replace(joined,lower=joined.lower+F(1,2)),
                    replace(joined,count=joined.count+1),
                    replace(joined,points=joined.points[:-1]),
                    replace(joined,pieces=joined.pieces+1),
                    replace(joined,source='other')):
            refused(lambda: emit(bad,q,a,lo,h))
        for bad in ({**obj(joined),'points':[True,*joined.points[1:]]},
                    {**obj(joined),'points':list(reversed(joined.points))},
                    {**obj(joined),'points':list(joined.points[:-1])}):
            refused(lambda: read_receipt(bad))
        refused(lambda: glue(left,certify(q,a,m+1,h+1,1)))
        refused(lambda: restrict(joined,lo-1,h))
        refused(lambda: refine(joined,(lo,)))
        print('PASS section',q,lo,m,h,'count',joined.count,'child sum',left.count+right.count)
    A,B,C = (certify(3,1,x,y,2) for x,y in ((3,10),(10,20),(20,100)))
    assert glue(glue(A,B),C) == glue(A,glue(B,C))
    refused(lambda: glue(A,certify(3,2,10,20,2)))
    refused(lambda: glue(certify(3,1,3,10,32),B))
    refused(lambda: certify_partition(3,1,(3,5,4,10)))
    print('PASS 4 section cases, 44 refusals, associativity, 3 extra refusals; no kernel acceptance')


if __name__ == '__main__':
    main()
