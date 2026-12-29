"""JMD/DASHI exact radix-fold and ordinary ascending finite sum replay.
Independent arithmetic controls; not an Agda or Lean kernel execution.
"""
from fractions import Fraction as Q
from itertools import product


def radix_sum(n, v):
    assert len(v) == 3**n
    if n == 0:
        return v[0]
    return sum((radix_sum(n-1, v[d::3]) for d in range(3)), Q(0))


def block_sum(m, n, v):
    assert len(v) == m*n
    return sum((sum(v[i*n:(i+1)*n], Q(0)) for i in range(m)), Q(0))


def main():
    blocks = groups = basis = 0
    for m, n in product(range(13), repeat=2):
        v = [Q((17*i+7*m-13*n)%53-26, 1+i%11) for i in range(m*n)]
        assert block_sum(m, n, v) == sum(v, Q(0))
        blocks += 1
    for n in range(9):
        N = 3**n
        for seed in range(4):
            x = [Q((11*i+seed*17)%43-21, 1+i%7) for i in range(N)]
            y = [Q((13*i+seed*23)%37-18, 1+i%5) for i in range(N)]
            for v in (x, y, [a*b for a,b in zip(x,y)], [a*a for a in x]):
                assert radix_sum(n,v) == sum(v,Q(0))
            groups += 1
    for k in range(81):
        v = [Q(int(i==k)) for i in range(81)]
        assert radix_sum(4,v) == 1
        basis += 1
    swap = lambda i: 40 if i==0 else 0 if i==40 else i
    x = [Q(i-40,7) for i in range(81)]
    y = [Q((i*19)%41-20,11) for i in range(81)]
    p = [x[swap(i)] for i in range(81)]
    q = [y[swap(i)] for i in range(81)]
    assert p[0] == x[40] and all(swap(swap(i))==i for i in range(81))
    assert sum(p)==sum(x) and sum(a*b for a,b in zip(p,q))==sum(a*b for a,b in zip(x,y))
    d = [p[i]-p[0] for i in range(1,81)]
    base = sum(x)/81-sum(d)/81
    reopened = [base]+[base+a for a in d]
    assert [reopened[swap(i)] for i in range(81)]==x
    print(f'PASS {blocks} block decompositions; {groups} radix-fold groups; {basis} basis fields; centered rank-40 reconstruction and metric invariance')


if __name__ == '__main__':
    main()
