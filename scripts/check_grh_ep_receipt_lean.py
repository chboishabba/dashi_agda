"""Exact scheduler-to-Lean source regression; not a kernel test."""
from dataclasses import asdict, replace
from fractions import Fraction as F
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / 'reference'))
from grh_ep_interval import certify, search
from grh_ep_receipt_lean import emit, read_receipt


def obj(rec):
    d = asdict(rec)
    d['lower'] = list(rec.lower.as_integer_ratio())
    return d


def refused(fn):
    try:
        fn()
    except (ValueError, ArithmeticError):
        return
    raise AssertionError('invalid receipt accepted')


def main():
    cases = [certify(3,1,3,4,32), certify(3,-2,3,10**8,1),
             certify(7,3,100,10**9,8), certify(4097,1,4097,10**16,4),
             certify(3,1,3,2**4095+123,1)]
    for rec in cases:
        assert read_receipt(json.loads(json.dumps(obj(rec)))) == rec
        src = emit(rec,rec.q,rec.a,rec.lo,rec.hi)
        assert src == emit(rec,rec.q,rec.a-rec.q,rec.lo,rec.hi)
        assert f'theorem receipt_count : {rec.count} ≤ publicCount {rec.q} {rec.a} {rec.hi}-publicCount {rec.q} {rec.a} {rec.lo}' in src
        assert '#print axioms receipt_count' in src
        assert not any(s in src for s in ('sorry','admit','native_decide','axiom '))
        if rec.count:
            assert 'unconditional_enclosed_interval_count' in src
            assert 'dyadic_log_enclosure 32' in src
            assert 'Finset.sum_range_succ' in src
        else:
            assert 'exact Nat.zero_le _' in src
        for bad in (replace(rec,count=rec.count+1), replace(rec,lower=rec.lower+1),
                    replace(rec,source='unverified'), replace(rec,a=rec.a+rec.q),
                    replace(rec,hi=rec.hi+1)):
            refused(lambda: emit(bad,rec.q,rec.a,rec.lo,rec.hi))
        for query in ((rec.q+1,rec.a,rec.lo,rec.hi),(rec.q,rec.a+1,rec.lo,rec.hi),
                      (rec.q,rec.a,rec.lo+1,rec.hi),(rec.q,rec.a,rec.lo,rec.hi+1)):
            refused(lambda: emit(rec,*query))
        for bad in ({**obj(rec),'count':True},{**obj(rec),'lower':[0,0]},
                    {**obj(rec),'lower':[2*rec.lower.numerator,2*rec.lower.denominator]},
                    {**obj(rec),'extra':0}):
            refused(lambda: read_receipt(bad))
        print('PASS source',rec.q,rec.pieces,'positive' if rec.count else 'zero',len(src.encode()),'bytes')
    assert cases[0].count == 0 and all(r.count>0 for r in cases[1:])
    print('PASS 5 source candidates, 65 mutation/scope/schema refusals; no Lean acceptance')


if __name__ == '__main__':
    main()
