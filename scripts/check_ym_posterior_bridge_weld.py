from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import prod

rng = Random(369)
checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

def subsets(n):
    return [s for k in range(n + 1) for s in combinations(range(n), k)]

# Original sparse labels, deliberately dependent posterior labels.
for n in range(1, 6):
    states = list(product((0, 1), repeat=n))
    p = F(1, 5)
    mu = {x: prod(p if b else 1-p for b in x) for x in states}
    for trial in range(20):
        groups = {x: rng.randrange(1, 2**n+1) for x in states}
        masses = {g: sum(mu[x] for x in states if groups[x] == g) for g in set(groups.values())}
        q = {(g,i): sum(mu[x]*x[i] for x in states if groups[x] == g)/masses[g]
             for g in masses for i in range(n)}
        for s in subsets(n):
            # Rational exponential Jensen: 2^(sum q) <= E 2^(sum x).
            # For all q>=1/2, square the resulting tail inequality.
            bad = sum(masses[g] for g in masses if all(q[g,i] >= F(1,2) for i in s))
            fine_mgf = sum(mu[x]*2**sum(x[i] for i in s) for x in states)
            check(fine_mgf == (1+p)**len(s))
            check(bad*bad*2**len(s) <= fine_mgf*fine_mgf)

# Exact parallel bridge conditional-product ANOVA. Arbitrary product
# weights and full functions, including high-order parity interactions.
for n in range(1, 6):
    states = list(product((0,1), repeat=n))
    ss = subsets(n)
    for trial in range(20):
        ps = [F(rng.randrange(1,10),10) for _ in range(n)]
        mu = {x:prod(ps[i] if x[i] else 1-ps[i] for i in range(n)) for x in states}
        f = {x:F(rng.randrange(-10,11),7) for x in states}
        def cond(s,x):
            z = [y for y in states if all(y[i]==x[i] for i in s)]
            return sum(mu[y]*f[y] for y in z)/sum(mu[y] for y in z)
        components = {}
        for s in ss:
            components[s] = {x: sum((-1)**(len(s)-len(t))*cond(t,x)
                                      for t in ss if set(t)<=set(s)) for x in states}
        energy = {s:sum(mu[x]*components[s][x]**2 for x in states) for s in ss}
        mean = sum(mu[x]*f[x] for x in states)
        var = sum(mu[x]*(f[x]-mean)**2 for x in states)
        check(var == sum(energy[s] for s in ss if s))
        for x in states:
            check(sum(components[s][x] for s in ss)==f[x])
        for i in range(n):
            exterior = tuple(j for j in range(n) if j!=i)
            check(sum(mu[x]*(f[x]-cond(exterior,x))**2 for x in states)
                  ==sum(energy[s] for s in ss if i in s))
        check(sum(len(s)*energy[s] for s in ss)<=n*var)
# Negative control: parity has n copies of its variance in the sum of
# single-coordinate forms, not a volume-free bound by parallel variance.
for n in range(1, 11):
    states = list(product((0,1), repeat=n))
    parity = {x: F((-1)**sum(x)) for x in states}
    mean = sum(parity.values())/len(states)
    var = sum((v-mean)**2 for v in parity.values())/len(states)
    local = []
    for i in range(n):
        def flip(x):
            return x[:i]+(1-x[i],)+x[i+1:]
        local.append(sum((parity[x]-(parity[x]+parity[flip(x)])/2)**2
                         for x in states)/len(states))
    check(var == 1 and sum(local) == n*var)
print(f'{checks} exact assertions PASS (finite posterior and product bridge algebra; not Wilson integration)')
