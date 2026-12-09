"""P.76 finite exact regression; no continuous Wilson or physical-gap test."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict


def run():
    n = 0
    def check(b):
        nonlocal n
        assert b
        n += 1
    # Conditional projections, good-law restriction, and rare gate error.
    states = list(product((-1, 1), repeat=3))
    for t in (1, 3, 9):
        w = {x:F(2)**(t*x[0]*x[1]+x[1]*x[2]) for x in states}
        Z = sum(w.values()); p = {x:v/Z for x,v in w.items()}
        for keep in ((), (0,), (1,2), (0,1,2)):
            fibres = defaultdict(list)
            for x in states: fibres[tuple(x[i] for i in keep)].append(x)
            for bad in ({states[0]}, {x for x in states if x[0]==x[1]}, {states[0],states[-1]}):
                eps = sum(p[x] for x in bad)
                for co in product((-1,0,1), repeat=4):
                    f = {x:F(co[0]+co[1]*x[0]+co[2]*x[1]+co[3]*x[2]) for x in states}
                    M = max(map(abs,f.values()))
                    full = good = vfull = vgood = err = F(0)
                    for cell in fibres.values():
                        mass = sum(p[x] for x in cell)
                        q = sum(p[x] for x in cell if x not in bad)
                        a = sum(p[x]*f[x] for x in cell if x not in bad)
                        b = sum(p[x]*f[x] for x in cell if x in bad)
                        mu = (a+b)/mass
                        full += mass*mu**2
                        vfull += sum(p[x]*(f[x]-mu)**2 for x in cell)
                        if q:
                            good += a*a/q
                            vgood += sum(p[x]*(f[x]-a/q)**2 for x in cell if x not in bad)
                        err += b*b/mass
                    check(-4*M*M*eps <= full-good <= M*M*eps)
                    check(0 <= vfull-vgood <= 5*M*M*eps)
                    check(err <= M*M*eps)
                    check(abs(full-good/(1-eps)) <= 5*M*M*eps)
    # Connected animals of size k in a finite graph: DFS walk coding bound.
    V=tuple(range(6)); adj={v:{(v-1)%6,(v+1)%6,(v+3)%6} for v in V}
    for root in V:
        for k in range(1,len(V)+1):
            seen=set()
            for subset in combinations(V,k):
                S=set(subset)
                if root not in S: continue
                walk=[]; visited=set()
                def dfs(v):
                    visited.add(v); walk.append(v)
                    for u in sorted(adj[v]&S):
                        if u not in visited:
                            dfs(u); walk.append(v)
                dfs(root)
                if visited!=S: continue
                check(len(walk)==2*(k-1)+1)
                check(set(walk)==S)
                check(tuple(walk) not in seen)
                seen.add(tuple(walk))
            check(len(seen)<=3**(2*(k-1)))
    # Two-copy union: assignment bound, including identical/correlated copies.
    for s in range(1,5):
        xs=list(product((0,1),repeat=s))
        for mode in ('independent','identical','opposite'):
            pi={(x,y):F(1,2**(2*s)) if mode=='independent' else F(int(y==x if mode=='identical' else y==tuple(1-i for i in x)),2**s) for x,y in product(xs,repeat=2)}
            for k in range(1,s+1):
                for S in combinations(range(s),k):
                    actual=sum(v for (x,y),v in pi.items() if all(x[j] or y[j] for j in S))
                    bound=F(0)
                    for a in product((0,1),repeat=k):
                        event=sum(v for (x,y),v in pi.items() if all((x,y)[b][j] for j,b in zip(S,a)))
                        n0=a.count(0); n1=k-n0
                        check(event**2<=F(1,2**(n0+n1)))
                        bound+=event
                    check(actual<=bound)
    print(f'{n} exact rational/integer controls PASS')

if __name__=='__main__': run()
