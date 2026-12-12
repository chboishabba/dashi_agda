"""Indexed zero/phase source-pattern regression on actual EP reference sections.
No analytic zeta, native, or kernel acceptance.
"""
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'reference'))
import grh_ep_interval as ep


def refused(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError('accepted invalid section')


def main():
    cuts=(3,1000,100000,3145731,6291459)
    leaves=[ep.certify(3,1,x,y,4) for x,y in zip(cuts,cuts[1:])]
    admitted=[ep._admit_section(x,x.q,x.a,x.lo,x.hi) for x in leaves]
    A,B,C,D=admitted
    with patch.object(ep,'log_bounds',side_effect=AssertionError('log replay')), \
         patch.object(ep,'error_upper',side_effect=AssertionError('cap replay')), \
         patch.object(ep,'certify_partition',side_effect=AssertionError('rectangle replay')), \
         patch.object(ep,'verify',side_effect=AssertionError('child replay')):
        join=ep._compose_sections
        trees=(join(join(join(A,B),C),D),join(join(A,join(B,C)),D),
               join(join(A,B),join(C,D)),join(A,join(join(B,C),D)),
               join(A,join(B,join(C,D))))
        assert all(x==trees[0] for x in trees)
        out=ep._project_section(trees[0])
        refused(lambda: join(A,replace(B,left_cap=B.left_cap+1)))
        refused(lambda: join(A,replace(B,a=2)))
        refused(lambda: join(A,C))
        refused(lambda: join(leaves[0],B))
    assert ep.verify(out,3,1,cuts[0],cuts[-1])
    assert out.lower==sum(x.lower for x in leaves)+2*sum(ep.error_upper(3,x) for x in cuts[1:-1])
    assert out.points==tuple(x for leaf in leaves for x in ep.partition_points(leaf)[:-1])+(cuts[-1],)
    left=ep.certify(3,1,3,3145731,4)
    right=ep.certify(3,1,3145731,6291459,3)
    assert left.count==right.count==0
    assert ep.glue(left,right).count==55049
    print('PASS five parenthesizations, zero arithmetic replay during composition, four refusals, exact replay and observed-zero recovery')


if __name__=='__main__':
    main()
