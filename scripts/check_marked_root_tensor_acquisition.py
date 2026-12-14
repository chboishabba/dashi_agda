"""Finite checks of marked integral acquisition (DASHI extension).
Donor: Jose Brox programme CP093-N1/N3/P1, 2026-12-14,
https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/main/research/intrinsic-comparison/derived-tensor-descent-and-integral-paths.md
No absolute shtuka identification or arithmetic degree inequality.
"""
from itertools import product
from math import gcd
from random import Random
from sympy import Matrix, diag, zeros
from sympy.matrices.normalforms import hermite_normal_form


def carry(m, rs):
    return divmod(sum(rs), m)


def clearing(m, s):
    return s * (m - 1) // m


def marked_cost(p, q, y, K):
    """y + K*A^r, over A=Z_(p); q are local Smith exponents."""
    for k in range(max(q, default=0) + 1):
        D = diag(*(p ** max(a - k, 0) for a in q))
        H = hermite_normal_form(K.row_join(D))
        if all(t.q == 1 for t in H.inv() * y):
            return k
    raise AssertionError('universal bound failed')


def brute_cost(p, q, y, K):
    for k in range(max(q, default=0) + 1):
        ds = [p ** max(a - k, 0) for a in q]
        for u in product(range(max(ds)), repeat=K.cols):
            x = y + K * Matrix(K.cols, 1, u)
            if all(int(v) % d == 0 for v, d in zip(x, ds)):
                return k
    raise AssertionError('no solution')


def two_term_tensor(p, m, d, j):
    """Degree-zero chains of two graded torsion resolutions; degrees -2,-1,0."""
    r = lambda a: (-a) % m
    # entries ordered by subsets {}, {0}, {1}, {0,1}
    gs = [sum(d), sum(d)+j[0], sum(d)+j[1], sum(d)+sum(j)]
    rr = [[r(d[0]), r(d[1])], [r(d[0]+j[0]), r(d[1])],
          [r(d[0]), r(d[1]+j[1])], [r(d[0]+j[0]), r(d[1]+j[1])]]
    def coeff(a, b, jump):
        return p ** ((r(a)+jump-r(b))//m)
    n1 = Matrix([[coeff(gs[1], gs[0], j[0]), coeff(gs[2], gs[0], j[1])]])
    n2 = Matrix([-coeff(gs[3], gs[1], j[1]), coeff(gs[3], gs[2], j[0])])
    a = coeff(d[0]+j[0], d[0], j[0]); b = coeff(d[1]+j[1], d[1], j[1])
    c1, c2 = Matrix([[a,b]]), Matrix([-b,a])
    q = [carry(m, x)[0] for x in rr]
    E = [Matrix([[p**q[0]]]), diag(p**q[1],p**q[2]), Matrix([[p**q[3]]])]
    B = [Matrix([[p**(1-q[0])]]), diag(p**(1-q[1]),p**(1-q[2])), Matrix([[p**(1-q[3])]])]
    assert n1*n2 == c1*c2 == zeros(1,1)
    assert n1*E[1] == E[0]*c1 and n2*E[2] == E[1]*c2
    assert c1*B[1] == B[0]*n1 and c2*B[2] == B[1]*n2
    for e,bk in zip(E,B):
        assert e*bk == bk*e == p*diag(*([1]*e.rows))
    # H0 index gcd(row); H-1 index in primitive rank-one kernel.
    def homology(D1,D2):
        x,y = map(int,list(D1)); g=gcd(x,y)
        return g,gcd(*map(abs,map(int,list(D2))))
    native, coarse = homology(n1,n2), homology(c1,c2)
    l = 0 if j[0]<=j[1] else 1; other=1-l
    assert native == tuple(p if r(sum(d)+shift)<j[l] else 1 for shift in (0,j[other]))
    return native,coarse


def main():
    carries=0; maxima=0
    for m in range(2,7):
        for s in range(1,6):
            best=0
            for rs in product(range(m), repeat=s):
                q,r=carry(m,rs)
                if r==0: best=max(best,q)
                for cut in range(1,s):
                    a,u=carry(m,rs[:cut]); b,v=carry(m,rs[cut:]); c,w=carry(m,(u,v))
                    assert (a+b+c,w)==(q,r)
                assert carry(3*m,tuple(3*x for x in rs))==(q,3*r)
                carries+=1
            assert best==clearing(m,s); maxima+=1
    rng=Random(369); marks=0
    for p in (2,3,5):
        for _ in range(36):
            q=[rng.randrange(3) for _ in range(3)]
            y=Matrix([rng.randrange(-3,4) for _ in q]); K=Matrix(3,2,[rng.randrange(-3,4) for _ in range(6)])
            assert marked_cost(p,q,y,K)==brute_cost(p,q,y,K); marks+=1
    assert marked_cost(3,[0,2],Matrix([1,0]),Matrix([0,1]))==0
    assert marked_cost(3,[0,2],Matrix([1,1]),zeros(2,0))==2
    chains=0
    for p in (2,3,5):
        for m in range(2,6):
            for d in product(range(m),repeat=2):
                for j in product(range(1,m),repeat=2):
                    two_term_tensor(p,m,d,j); chains+=1
    assert two_term_tensor(3,3,(1,1),(1,1))==((1,3),(1,1))
    print(f'PASS: {carries} carry tuples, {maxima} sharp maxima, {marks} marked cosets, {chains} derived chain comparisons; forced worst-case and hidden Tor controls PASS')

if __name__=='__main__':
    main()
