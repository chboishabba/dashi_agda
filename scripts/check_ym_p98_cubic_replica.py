"""Exact finite algebra for P.98 cubic connected forcing; not Wilson integration."""
from itertools import product


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def phase(values):
    a, b, c = values
    return a-c, b-c


def connected(n, scopes):
    seen = {0}
    while True:
        new = seen.union(*(set(s) for s in scopes if seen.intersection(s)))
        if new == seen:
            return len(seen) == n
        seen = new


def check(edges, marks):
    n = 3
    states = list(product(range(2), repeat=n))
    def weight(state):
        w = 1
        for scope, table in edges:
            w *= table[tuple(state[i] for i in scope)]
        return w
    def value(state, mark):
        scope, table = mark
        return table[tuple(state[i] for i in scope)]
    weights = [weight(s) for s in states]
    vals = [[value(s, m) for m in marks] for s in states]
    z = sum(weights)
    def moment(*indices):
        from math import prod
        return sum(w*prod(v[i] for i in indices) for w, v in zip(weights, vals))
    target = 3*(z*z*moment(0,1,2)-z*(moment(0,1)*moment(2)+moment(0,2)*moment(1)+moment(1,2)*moment(0))+2*moment(0)*moment(1)*moment(2))
    sums = [[0,0] for _ in range(1 << len(edges))]
    checks = 0
    for inds in product(range(len(states)), repeat=3):
        copies = [states[i] for i in inds]
        ph = (1,0)
        for j in range(3):
            ph = mul(ph, phase([vals[i][j] for i in inds]))
        factors = []
        for scope, table in edges:
            def triple(shifts):
                from math import prod
                return prod(table[tuple(copies[(k+d)%3][i] for i,d in zip(scope,shifts))] for k in range(3))
            full = triple((0,)*len(scope))
            low = min(triple(ds) for ds in product(range(3), repeat=len(scope)))
            factors.append((low, full-low))
        from math import prod
        expanded = 0
        for mask in range(len(sums)):
            coeff = prod(pair[(mask >> i)&1] for i,pair in enumerate(factors))
            expanded += coeff
            sums[mask][0] += coeff*ph[0]
            sums[mask][1] += coeff*ph[1]
        assert expanded == prod(weights[i] for i in inds)
        checks += 1
    assert tuple(map(sum, zip(*sums))) == (target,0)
    checks += 1
    # Mark supports cover the three sites in these fixtures. Contract each
    # whole support, including a signed difference's union, before connectivity.
    for mask, pair in enumerate(sums):
        scopes = [m[0] for m in marks] + [e[0] for i,e in enumerate(edges) if mask & (1<<i)]
        if not connected(n, scopes):
            assert pair == [0,0]
            checks += 1
    return checks


def main():
    checks = 0
    for seed in range(1,9):
        def table(scope, salt):
            return {x: 1+(sum((i+salt+1)*v for i,v in enumerate(x))**2+seed*salt*sum(x))%7 for x in product(range(2), repeat=len(scope))}
        for scopes in [((0,1),(1,2)), ((0,1),(1,2),(0,1,2)), ((0,1),(0,1),(1,2))]:
            edges = [(s,table(s,j+1)) for j,s in enumerate(scopes)]
            marks = [((0,), {(0,): -2,(1,): 3}), ((1,), {(0,): 4,(1,): -1}), ((2,), {(0,): 0,(1,): 5})]
            checks += check(edges,marks)
            # D is a complete signed difference, not two absolute estimates.
            marks[1] = ((1,2), {(a,b): 3*a-2*b for a,b in product(range(2),repeat=2)})
            checks += check(edges,marks)
    print(f'{checks} exact finite assertions PASS')


if __name__ == '__main__':
    main()
