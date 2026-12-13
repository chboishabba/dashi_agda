"""Exact stationary path controls for endpoint switching. No Wilson sampling."""
from fractions import Fraction as F
from itertools import product


def check(pi, kernel, f, m, eigenvalue=None):
    states = range(len(pi))
    assert sum(pi) == 1 and all(sum(row) == 1 for row in kernel)
    assert all(pi[i]*kernel[i][j] == pi[j]*kernel[j][i]
               for i, j in product(states, repeat=2))
    assert sum(p*x for p, x in zip(pi, f)) == 0
    assert sum(p*x*x for p, x in zip(pi, f)) == 1
    k = kernel
    for _ in range(m-1):
        k = [[sum(row[t]*kernel[t][j] for t in states)
              for j in states] for row in k]
    h = [sum(p*x for p, x in zip(row, f)) for row in k]
    if eigenvalue is None:
        assert len({a*b for a, b in zip(h, f)}) > 1
    else:
        assert h == [eigenvalue**m*x for x in f]
    paths = list(product(states, repeat=3))
    w = [pi[y]*k[y][x]*k[x][z] for y, x, z in paths]
    initial = [f[x] for y, x, z in paths]
    anchor = {i: [h[t[i]] for t in paths] for i in (0, 2)}

    def norm2(v):
        return sum(p*x*x for p, x in zip(w, v))

    def dist2(v, u):
        return norm2([a-b for a, b in zip(v, u)])

    loss = 1-norm2(anchor[0])
    d2 = dist2(anchor[0], anchor[2])
    assert 0 <= d2 <= 2*loss
    h2 = [sum(p*x for p,x in zip(row,h)) for row in k]
    assert 2*loss-d2 == 2*sum(p*(x-y)**2 for p,x,y in zip(pi,f,h2))
    masks = [(i, j) for i in (0, 2) for j in (i, 1, 2-i)]
    partitions = {}
    for mask in masks:
        groups = {}
        for n, t in enumerate(paths):
            groups.setdefault(tuple(t[i] for i in mask), []).append(n)
        partitions[mask] = [(g, sum(w[n] for n in g)) for g in groups.values()]

    def project(v, mask):
        out = [None]*len(v)
        for group, mass in partitions[mask]:
            avg = sum(w[n]*v[n] for n in group)/mass
            for n in group:
                out[n] = avg
        return out

    if eigenvalue is not None:
        g = initial
        for s in range(8):
            i = 2*(s%2)
            g = project(g, (i,i))
            assert g == [eigenvalue**(m*(1+2*s))*f[t[i]] for t in paths]
            assert norm2(g) == eigenvalue**(2*m*(1+2*s))

    for i in anchor:
        assert project(initial, (i, i)) == anchor[i]
        assert dist2(initial, anchor[i]) == loss

    def walk(v, last, switches, depth):
        if not depth:
            return 0
        count = 0
        for mask in masks:
            i = mask[0]
            s = switches + int(last is not None and last != i)
            u = project(v, mask)
            assert norm2(v)-norm2(u) == dist2(v, u)
            # Square only the positive remainder after moving rational terms.
            rem = 1-norm2(u)+dist2(u, anchor[i])-loss-s*s*d2
            assert rem <= 0 or rem*rem <= 4*s*s*loss*d2
            count += 1 + walk(u, i, s, depth-1)
        return count

    return walk(initial, None, 0, 3)


def main():
    # Lazy mixture of identity, conditioning on {0}|{1,2}, and full refresh.
    pi = [F(1, 6), F(1, 3), F(1, 2)]
    kernel = [[F(i == j, 3)+pi[j]/3+
               (pi[j]/(3*(pi[0] if i == 0 else 1-pi[0])) if (i == 0) == (j == 0) else 0)
               for j in range(3)] for i in range(3)]
    count = sum(check(pi, kernel, [1, 1, -1], m) for m in (1, 3))
    # TG66 symmetric transfer, including the nearly frozen limit.
    for r in (F(0), F(3, 4), F(999, 1000)):
        a, b = (1+r)/2, (1-r)/2
        for m in (1, 4):
            count += check([F(1, 2)]*2, [[a, b], [b, a]], [1, -1], m, r)
    print(f"PASS {count} exact endpoint projection prefixes")


if __name__ == "__main__":
    main()

    from sympy import Matrix, Rational, diag, eye, limit, ones, simplify, sqrt, symbols
    e = symbols('e', positive=True)
    x = Rational(1, 2)
    y = x+e
    u = Matrix([1, -1, 0])/sqrt(2)
    v = Matrix([1, 1, -2])/sqrt(6)
    K = (ones(3)/3)*(1-x)+x*eye(3)+e*u*u.T
    assert simplify(K*u-y*u).is_zero_matrix and simplify(K*v-x*v).is_zero_matrix
    assert (u.T*diag(1, 0, 0)*v)[0] != 0
    assert limit((x-y)**2/(x*y), e, 0) == 0 and 1-x**2 == Rational(3, 4)
    print('BC5 pair PASS')
