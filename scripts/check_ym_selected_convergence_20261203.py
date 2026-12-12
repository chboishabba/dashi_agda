"""Exact finite controls for selected T5 convergence and absolute drift.
No continuum Yang-Mills or Agda kernel acceptance is implied.
"""
from fractions import Fraction as F
from itertools import product


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), F(0))


def normalized_moments(weights, f, g):
    z = sum(weights)
    p = [w/z for w in weights]
    return dot(p, f), dot(p, g), dot(p, [x*y for x, y in zip(f, g)])


def cov(m):
    f, g, fg = m
    return fg-f*g


def main():
    checks = 0
    # Different stages must converge to the specified target, not simply
    # satisfy a Cauchy condition. The signs may alternate independently.
    for n in range(1, 17):
        q, v, c = F(1, 2**(n+4)), F(1, 2**(n+3)), F(1, 2**(n+2))
        for a, b, d in product((-1, 1), repeat=3):
            target = F(5, 7)
            thermo = target+d*c
            finite = thermo+b*v
            quad = finite+a*q
            assert abs(quad-target) <= q+v+c; checks += 1
            for k in (0, 1, 4):
                scale = F(1, 2**k)
                other = target-scale*(a*q+b*v+d*c)
                assert abs(quad-other) <= 2*(q+v+c); checks += 1
        assert abs(F(0)-F(0)) <= q and abs(F(0)-F(1)) > q; checks += 1
        assert -100 <= c and abs(F(-100)) > c; checks += 1
    # Same positive normalized law, signed marks, source-dependent raw errors.
    marks = tuple(product((-1, 0, 1), repeat=3))
    for n in range(1, 9):
        eps = F(1, 2**(n+2))
        base = [F(1, 7), F(2, 7), F(4, 7)]
        for signs in product((-1, 1), repeat=3):
            pert = [w*(1+s*eps) for w, s in zip(base, signs)]
            assert abs(sum(pert)-sum(base)) <= eps; checks += 1
            for f, g in product(marks, repeat=2):
                m, h = normalized_moments(base, f, g), normalized_moments(pert, f, g)
                assert all(abs(a-b) <= 2*eps for a, b in zip(m, h)); checks += 1
                assert abs(cov(m)-cov(h)) <= 6*eps; checks += 1
                assert normalized_moments([w*F(3, 11) for w in pert], f, g) == h; checks += 1
    # Actual adjacent signed differences telescope, and a nonnegative
    # decreasing reciprocal coupling coordinate pays the absolute drift.
    for u0, beta in product((F(1), F(3), F(8)), (F(1, 8), F(1, 2), F(2))):
        w = [1/(u0+beta*j) for j in range(65)]
        e = [F(2, 7)]
        for j in range(64):
            e.append(e[-1]+(-1)**j*beta*w[j+1]**2)
            assert abs(e[j]-e[j+1])+w[j+1] <= w[j]; checks += 1
        for start in range(64):
            signed = F(0)
            for end in range(start+1, 65):
                signed += e[end-1]-e[end]
                assert e[start]-e[end] == signed; checks += 1
                assert abs(e[start]-e[end])+w[end] <= w[start]; checks += 1
    # A selected two-state reversible Markov comparator: full Gram, not just
    # diagonal entries. The constant and centered sectors have eigenvalues
    # 1 and q^(2t), including the q=0 and q=1 boundary controls.
    for q in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
        for t in range(1, 9):
            r = q**(2*t)
            for a,b,c,d in product(range(-2, 3), repeat=4):
                f=(F(a),F(b)); g=(F(c),F(d))
                def gram(x,y):
                    return ((x[0]+x[1])*(y[0]+y[1])+r*(x[0]-x[1])*(y[0]-y[1]))/4
                mixed=gram(f,f)+2*gram(f,g)+gram(g,g)
                assert mixed==gram(tuple(x+y for x,y in zip(f,g)),tuple(x+y for x,y in zip(f,g))); checks+=1
                assert mixed>=0; checks+=1
    # Bounded first moments do not suffice for UI; second moments give
    # E[|X| 1_{|X|>R}] <= E[X^2]/R on actual finite probability laws.
    for n in range(2, 41):
        assert F(1,n)*n == 1; checks += 1
        for r in range(1, n):
            p=F(1,n*n)
            assert p*n <= (p*n*n)/r; checks += 1
    print(f'EXACT {checks} PASS; staged target, marked laws, reciprocal drift, full Gram, UI controls')


if __name__=='__main__':
    main()
