"""PEqualNP promise-cover geometry: finite independent reference, not a solver bound."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
import json


def graph(F, n):
    E = {(2*i, 2*i+1) for i in range(n)}
    groups = []; j = 2*n
    for c in F:
        I = list(range(j, j+len(c))); j += len(c); groups.append(I)
        E.update(combinations(I, 2))
        E.update((2*i+b, v) for (i,b),v in zip(c,I))
    return j, sorted(E), groups


def cover(E, S):
    return all(a in S or b in S for a,b in E)


def defect(F, t):
    return t.count(2) + sum(not any(t[i] in (b,2) for i,b in c) for c in F)


def lift(F, t, groups):
    S = {2*i+b for i,a in enumerate(t) for b in (0,1) if a in (b,2)}
    for c,I in zip(F,groups):
        skip = next((j for j,(i,b) in enumerate(c) if t[i] in (b,2)), -1)
        S.update(v for j,v in enumerate(I) if j != skip)
    return S


def optimum(E):
    @lru_cache(None)
    def go(R):
        if not R: return 0
        a,b = R[0]
        return 1 + min(go(tuple(e for e in R if v not in e)) for v in (a,b))
    return go(tuple(E))


def thread(k,a,b):
    return min((sum(x),x) for x in product((0,1),repeat=2*k)
               if all(u or v for u,v in zip((a,)+x,x+(b,))))


def subdivide(n,E,k,S):
    T = set(S); H=[]; j=n
    for a,b in E:
        I=list(range(j,j+2*k)); j+=2*k
        cost,x=thread(k,int(a in S),int(b in S))
        assert cost==k+int(a not in S and b not in S)
        T.update(v for v,z in zip(I,x) if z)
        H.extend(zip([a]+I,I+[b]))
    return j,H,T


def circuit(n,E,S):
    G=[]; owned={a:[] for a in S}
    for a,b in E:
        if a in S: owned[a].append(b)
        else: owned[b].append(a)
    def gate(op,a,b):
        G.append((op,a,b)); return n+len(G)-1
    def fold(op,L):
        p,*tail=L
        for q in tail: p=gate(op,p,q)
        return p
    terms=[gate('and',a,fold('or',L)) for a,L in sorted(owned.items()) if L]
    return G,fold('or',terms)


def ev(C,x):
    G,out=C; V=list(x)
    for op,a,b in G: V.append((V[a]&V[b]) if op=='and' else (V[a]|V[b]))
    return V[out]


def sat(F,x):
    return all(any(x[i]==b for i,b in c) for c in F)


def main():
    C=Counter(); rng=Random(369)
    for k in range(1,7):
        for a,b in product((0,1),repeat=2):
            d,_=thread(k,a,b); assert d==k+int(not(a or b)); C['thread_endpoints']+=1
    clauses=[()]+[(x,) for x in product(range(2),(0,1))]
    clauses += list(product(list(product(range(2),(0,1))),repeat=2))
    formulas=[()]+[(c,) for c in clauses]+list(product(clauses,repeat=2))
    formulas += [tuple(tuple((i,0) for i in range(n)) for _ in range(2)) for n in range(1,7)]
    for F in formulas:
        # Dense occurring-variable renaming, retaining duplicates and empty clauses.
        ids=sorted({i for c in F for i,b in c}); m=len(ids)
        F=tuple(tuple((ids.index(i),b) for i,b in c) for c in F)
        P=tuple(c+((m,1),) for c in F)+(((m,0),),)
        n=m+1; N,E,I=graph(P,n); B=n+sum(len(c)-1 for c in P)
        baseline=lift(P,(1,)*n,I); assert cover(E,baseline) and len(baseline)==B+1
        best=B+1; witness=None
        for t in product((0,1,2),repeat=n):
            S=lift(P,t,I); d=defect(P,t)
            assert cover(E,S) and len(S)==B+d; C['ternary_lifts']+=1
            if B+d<best: best=B+d; witness=t
        assert optimum(E)==best; C['independent_cover_optima']+=1
        yes=any(sat(F,x) for x in product((0,1),repeat=m))
        assert best==B+int(not yes); C['promise_checks']+=1
        if witness is not None:
            assert 2 not in witness and witness[-1]==0 and sat(F,witness[:-1]); C['source_reopens']+=1
        # Reverse arbitrary hub assignments through exact odd-thread cost, not only covers.
        for _ in range(3):
            S={i for i in range(N) if rng.randrange(2)}
            M,H,T=subdivide(N,E,3,S)
            assert cover(H,T) and len(T)==len(S)+3*len(E)+sum(a not in S and b not in S for a,b in E)
            C['thread_reopens']+=1
        M,H,T=subdivide(N,E,3,baseline)
        assert cover(H,T) and len(T)==B+1+3*len(E)
        D=circuit(M,H,T); assert len(D[0])==len(H)+len(T)-1
        for _ in range(24):
            x=tuple(rng.randrange(2) for _ in range(M))
            assert ev(D,x)==any(x[a] and x[b] for a,b in H); C['circuit_replays']+=1
        C['compiled_promises']+=1
    # Large collective move although the gap is just one.
    for m in range(1,9):
        P=tuple(((i,0),(m,1)) for i in range(m))+(((m,0),),)
        zeros=[t for t in product((0,1,2),repeat=m+1) if defect(P,t)==0]
        assert zeros==[(0,)*(m+1)]; assert defect(P,(1,)*(m+1))==1
        C['collective_plateaux']+=1
    print(json.dumps(dict(status='PASS',stats=dict(C)),sort_keys=True))


if __name__=='__main__': main()
