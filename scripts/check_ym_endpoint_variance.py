"""Exact stationary endpoint tests on reversible chains, not Wilson samples."""
from fractions import Fraction as F
from itertools import product

checks = 0


def check(condition):
    global checks
    if not condition:
        raise AssertionError("endpoint variance regression")
    checks += 1


def fixture(a, b, period):
    pi = (F(1, 2), F(1, 4), F(1, 4))
    states = range(3)
    modes = ((1, 1, 1), (-1, 1, 1), (0, 1, -1))
    norms = [sum(p*u*u for p, u in zip(pi, f)) for f in modes]
    r = (F(1), a, b)

    def kernel(x, y, n):
        return sum(t**n*f[x]*f[y]/c for t, f, c in zip(r, modes, norms))

    pairs = list(product(states, repeat=2))
    P = {(x, y): pi[y]*kernel(x, y, 1) for x, y in pairs}
    check(min(P.values()) > 0)
    for x in states:
        check(sum(P[x, y] for y in states) == 1)
    for x, y in pairs:
        check(pi[x]*P[x, y] == pi[y]*P[y, x])
    path = {(y, x, z): pi[x]*P[x, y]*P[x, z]
            for y, x, z in product(states, repeat=3)}
    mass = {(y, z): sum(path[y, x, z] for x in states) for y, z in pairs}
    for weights in [(t**period for t in r), (0, a**period, b**period),
                    (0, 1, 0), (0, 0, 1), (2, 3, 4)]:
        weights = tuple(weights)
        t = [F(w, sum(weights)) for w in weights]
        terms = list(zip(t, r, modes, norms))
        R = [sum(w*f[x]**2/c for w, u, f, c in terms) for x in states]
        loss = [sum(w*(1-u*u)*f[x]**2/c for w, u, f, c in terms)
                for x in states]
        W, A, J = {}, {}, {}
        for y, z in pairs:
            W[y,z] = sum(w*f[y]*f[z]/(c*u*u) for w, u, f, c in terms)
            A[y,z] = (R[y]+R[z])/2
            J[y,z] = sum(w*(f[y]-f[z])**2/(2*c) for w, u, f, c in terms)
            if weights[0] == 1:
                check(W[y,z] == kernel(y, z, period-2)/sum(weights) > 0)
        if not weights[0]:
            check(min(W.values()) < 0 < max(W.values()))
        check(sum(mass[k]*W[k] for k in pairs) == 1)
        check(sum(mass[k]*max(0, -W[k]) for k in pairs)
              <= sum(w*(u**-2-1)/2 for w, u, f, c in terms))
        delta = sum(pi[x]*loss[x] for x in states)
        check(sum(mass[k]*J[k] for k in pairs) == delta)
        for B in [(2, -4, 1), (1, 1, 1), (0, 0, 1)]:
            m0 = sum(pi[x]*B[x] for x in states)
            mr = sum(pi[x]*R[x]*B[x] for x in states)
            H = [(v-m0)**2 for v in B]
            vr = sum(pi[x]*R[x]*(B[x]-mr)**2 for x in states)
            v0 = sum(pi[x]*H[x] for x in states)
            signed = diff = forward = removed = 0
            for y, z in pairs:
                k = (y, z)
                p = [path[y,x,z]/mass[k] for x in states]
                m = sum(p[x]*B[x] for x in states)
                v = sum(p[x]*(B[x]-m)**2 for x in states)
                h = v+(m-m0)**2
                signed += mass[k]*W[k]*(v+(m-mr)**2)
                diff += mass[k]*(W[k]-1)*h
                forward += mass[k]*A[k]*h
                removed += mass[k]*J[k]*h
            check(signed == vr)
            check(vr-v0 == diff-(mr-m0)**2)
            actual = sum(pi[x]*R[x]*H[x] for x in states)
            check(forward == actual-sum(pi[x]*loss[x]*H[x] for x in states)+removed)
            check(abs(forward-actual) <= delta*(max(H)-min(H)))


if __name__ == "__main__":
    for a, b in [(F(1, 3), F(1, 4)), (F(4, 5), F(7, 8)),
                 (F(99, 100), F(99, 100)), (F(1, 30), F(1, 500))]:
        for period in (3, 4, 7, 16):
            fixture(a, b, period)
    print(f"PASS {checks} exact endpoint variance checks")
