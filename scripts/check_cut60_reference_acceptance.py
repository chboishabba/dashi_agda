#!/usr/bin/env python3
"""Public finite probability reference admission, independent of proof kernels."""
from fractions import Fraction as F
from random import Random


def admit(rows, eps):
    lo, hi = [F(0)], [F(0)]
    for center, radius in rows:
        lo.append(lo[-1] + center - radius)
        hi.append(hi[-1] + center + radius)
    l, h = lo[-1], hi[-1]
    if l <= 0 or eps < 0:
        return None
    if any(b-a+h-l > eps*l for a,b in zip(lo,hi)):
        return None
    return [a/h for a in lo], [b/l for b in hi]


def main():
    rng = Random(60)
    checked = accepted = refused = cells = assertions = 0
    for _ in range(240):
        weights = [F(rng.randrange(10),7) for _ in range(rng.randrange(1,7))]
        if not sum(weights):
            weights[0] = F(1)
        total = sum(weights)
        truth = [F(0)]
        for w in weights:
            truth.append(truth[-1] + w/total)
        for eps in (F(-1,10), F(0), F(1,16), F(1,4)):
            for radius in (F(0), F(1,4096), F(1,16), total):
                rows = [(w + radius*F(rng.randrange(-2,3),2),radius) for w in weights]
                b = admit(rows,eps)
                checked += 1
                if b is None:
                    refused += 1
                    continue
                accepted += 1
                lo,hi = b
                assert eps >= 0 and all(a <= t <= h and h-a <= eps for a,t,h in zip(lo,truth,hi))
                assertions += 1
                d = 64
                counts = [0]*len(weights)
                reject = 0
                for k in range(d):
                    a,h = F(k,d), F(k+1,d)
                    i = next((i for i in range(len(weights)) if hi[i] <= a and h <= lo[i+1]),None)
                    if i is None:
                        reject += 1
                    else:
                        assert truth[i] <= a < h <= truth[i+1]
                        counts[i] += 1
                        assertions += 1
                    cells += 1
                assert sum(counts)+reject == d
                assert F(reject,d) <= 2*(len(weights)+1)*(eps+F(1,d))
                assert all(F(c,d) <= w/total <= F(c+reject,d) for c,w in zip(counts,weights))
                assert sum(w/total-F(c,d) for c,w in zip(counts,weights)) == F(reject,d)
                assertions += 4
    assert accepted+refused == checked
    assert admit([(F(0),F(0))],F(1)) is None
    assert admit([(F(1),F(0))],F(-1)) is None
    assertions += 3
    print(f'PASS {assertions} exact assertions; {checked} admissions; {accepted} accepted; {refused} refused; {cells} grid cells')


if __name__ == '__main__':
    main()
