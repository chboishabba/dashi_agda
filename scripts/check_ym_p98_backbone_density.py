"""Exact finite controls for P.98 path-density estimates and thermal spectators.
Not continuous Wilson integration or a mass-gap certificate.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from collections import defaultdict

checks = 0

def ck(v):
    global checks
    assert v
    checks += 1

# Actual P.98 periodic four-dimensional skeleton, plaquette ownership,
# and retained factor-support graph. Each original face appears once.
for side, b in ((6, 2), (6, 3), (8, 2)):
    def shift(x, i):
        return tuple((v + (k == i)) % side for k, v in enumerate(x))
    def removed(e):
        x, i = e
        return all(x[j] % b == 0 for j in range(4) if j != i)
    faces = []
    parent = {}
    def root(e):
        while parent[e] != e:
            parent[e] = parent[parent[e]]
            e = parent[e]
        return e
    for x in product(range(side), repeat=4):
        for i, j in combinations(range(4), 2):
            p = ((x, i), (shift(x, i), j), (shift(x, j), i), (x, j))
            E = [e for e in p if removed(e)]
            ck(len(E) <= 2)
            for e in E:
                parent.setdefault(e, e)
            if len(E) == 2:
                parent[root(E[0])] = root(E[1])
            faces.append((p, E))
    groups = defaultdict(list)
    for n, (p, E) in enumerate(faces):
        key = ('component', root(E[0])) if E else ('untouched', n)
        groups[key].append(p)
    roots = (side // b)**4
    ck(sum(len(ps) == 24 for ps in groups.values()) == roots)
    ck(sum(len(ps) == 6 for ps in groups.values()) == 4*(b-2)*roots)
    ck(sum(map(len, groups.values())) == len(faces) == 6*side**4)
    incidence = defaultdict(set)
    for C, ps in groups.items():
        ck(len(ps) in (1, 6, 24))
        for p in ps:
            for e in p:
                if not removed(e):
                    incidence[e].add(C)
    adj = defaultdict(set)
    for owners in incidence.values():
        ck(len(owners) <= 6)
        for C in owners:
            adj[C].update(owners - {C})
    ck(max(map(len, adj.values())) <= 576)

# All-set cap, including dependent flags. Uniform sampling of m occupied
# coordinates out of N has negative dependence, but no independence.
for N in range(3, 10):
    for m in range(1, N):
        rho = F(m, N)
        for n in range(1, N+1):
            dist = [F(comb(n, k)*comb(N-n, m-k), comb(N, m))
                    if 0 <= m-k <= N-n else F(0)
                    for k in range(min(n, m)+1)]
            ck(sum(dist) == 1)
            for k in range(1, n+1):
                both = F(comb(N-k, m-k), comb(N, m)) if k <= m else F(0)
                ck(both <= rho**k)
                ck(sum(dist[k:]) <= comb(n, k)*rho**k)
            for z in (F(1), F(3, 2), F(2), F(5)):
                ck(sum(w*z**k for k, w in enumerate(dist)) <= (1+rho*(z-1))**n)
# Positively correlated flags: all or none, mass rho^N on all.
for N in range(2, 12):
    for rho in (F(1, 2), F(1, 4), F(1, 10)):
        for n in range(1, N+1):
            for k in range(1, n+1):
                ck(rho**N <= rho**k)
                ck(rho**N <= comb(n, k)*rho**k)
            for z in (F(2), F(3), F(8)):
                ck(1-rho**N+rho**N*z**n <= (1+rho*(z-1))**n)
# Explicit density threshold: if rho <= (4*Delta^2)^(-d),
# then a connected n-animal with at least ceil(n/d) bad vertices
# costs <= N * 2^(-n) after the deterministic union bound.
for Delta, d, n in product((2, 4, 12, 576), (2, 3, 5, 9), range(1, 31)):
    rho = F(1, (4*Delta**2)**d)
    k = (n+d-1)//d
    ck(Delta**(2*(n-1))*comb(n, k)*rho**k <= F(1, 2**n))

# Exact normalized periodic local mark of a product of gapped two-state
# positive transfers. Independent spectators change the partition ratio,
# never the local periodic mark. Both temporal arcs are retained.
for lam, M, M0, k in product((F(1,2), F(2,3), F(3,4)), (20, 24, 32), (8, 12), (1, 2)):
    r = M//4
    q = (1+lam**k)/2  # threshold strictly above the one-particle increment
    def C(m, t):
        return (lam**t + lam**(m-t))/(1+lam**m)
    def D(m, t):
        return C(m,t)-2*C(m,t+k)+C(m,t+2*k)
    y = lam**k
    psi = (1-q*y)*(1-q/y)
    Q = (1+q*q)*D(M,r)-q*(D(M,r-k)+D(M,r+k))
    ck(D(M,r)>0 and Q == psi*D(M,r) and Q<0)
    for N in (1, 2, 3, 8):
        ZM = (1+lam**M)**N
        Z0 = (1+lam**M0)**N
        spectators = (1+lam**M)**(N-1)
        ck(C(M,r) == (lam**r+lam**(M-r))*spectators/ZM)
        ck(Z0/ZM == ((1+lam**M0)/(1+lam**M))**N)
        ck(Z0/ZM > 1)
        # Thermal high-high for the local transition: spectators carry
        # common absolute energy; normalizing the local mark cancels them.
        high = sum(F(comb(N-1,j))*lam**(M*j) for j in range(1,N))
        ck(high/spectators == 1-F(1,spectators))
        ck(0 <= high/spectators < 1)
# Deterministic aggregate energy and regular trial-residual budget.
for L in product(range(1, 6), repeat=4):
    total = sum(L)
    for R in range(1, 7):
        ck(sum(x*x for x in L if x <= R) <= R*total)
        ck(sum(x > R for x in L)*R <= total)
print(f'PASS {checks} exact assertions')
