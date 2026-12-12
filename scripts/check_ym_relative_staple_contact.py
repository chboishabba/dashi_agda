"""Exact geometry and conditional-product controls for P.57.
Finite Z2 Wilson conditional fixture, not continuous compact-simple Wilson.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
import random


def geometry(d, L):
    sites = list(product(range(L), repeat=d))
    def shift(x, j, s):
        y = list(x); y[j] = (y[j] + s) % L
        return tuple(y)
    def edge(x, i):
        return (x, i)
    def staples(x, i):
        out = []
        for j in range(d):
            if i == j:
                continue
            y = shift(x, j, 1); z = shift(x, j, -1)
            out.append(frozenset((edge(x, j), edge(y, i), edge(shift(x, i, 1), j))))
            out.append(frozenset((edge(z, j), edge(z, i), edge(shift(z, i, 1), j))))
        return out
    def probe(e):
        x, i = e; j = (i+1) % d
        return frozenset((edge(shift(x,j,-1),i),edge(shift(x,j,1),i)))
    words = {}
    faces = []
    for x in sites:
        for i in range(d):
            words[edge(x,i)] = [u | v for u,v in combinations(staples(x,i),2)]
            for j in range(i+1,d):
                faces.append(frozenset((edge(x,i),edge(x,j),edge(shift(x,i,1),j),edge(shift(x,j,1),i))))
    return sites, shift, staples, probe, words, faces


def run():
    checks = 0
    def check(ok):
        nonlocal checks
        assert ok
        checks += 1
    for d in (3,4):
        sites, shift, staples, probe, words, faces = geometry(d,6)
        owners = {probe(e): e for e in words}
        check(len(owners)==len(words))
        seen = {e:0 for e in words}
        # Candidate pairs checked from each original word, not a dense all-star loop.
        for e, terms in words.items():
            for term in terms:
                for u,v in combinations(term,2):
                    owner = owners.get(frozenset((u,v)))
                    if owner is not None:
                        check(owner==e); seen[owner]+=1
        check(all(n==1 for n in seen.values()))
        for i, parity in product(range(d), (0,1)):
            I = {(x,i) for x in sites if sum(x[j] for j in range(d) if j!=i)%2==parity}
            check(all(len(I & p)<=1 for p in faces))
            check(all(probe(e)<=I for e in words if e[1]==i and e not in I))
    # Actual conditional Z2 Wilson weight at frozen exterior, 3D side six.
    sites, shift, staples, probe, words, faces = geometry(3,6)
    I = [((x,y,0),0) for x in (0,1) for y in (0,2,4)]
    index = {e:i for i,e in enumerate(I)}
    B = [e for e in words if probe(e)<=set(I)]
    affected = [e for e, terms in words.items() if any(set(I)&t for t in terms)]
    touched = [p for p in faces if set(I)&p]
    check(len(B)==6)
    states = list(product((-1,1),repeat=len(I)))
    rng = random.Random(57)
    for rep in range(4):
        ext = {e:rng.choice((-1,1)) for e in words if e not in index}
        def val(e,s):
            return s[index[e]] if e in index else ext[e]
        def hol(term,s):
            return prod(val(e,s) for e in term)
        def weight(s):
            return F(2)**sum(hol(p,s) for p in touched)
        w = [weight(s) for s in states]; Z=sum(w); w=[v/Z for v in w]
        p = [sum(v for v,s in zip(w,states) if s[i]==1) for i in range(len(I))]
        for v,s in zip(w,states):
            check(v==prod(p[i] if x==1 else 1-p[i] for i,x in enumerate(s)))
        def E(f):
            return sum(v*x for v,x in zip(w,f))
        def proj(f, keep):
            sums={}; masses={}
            keys=[tuple(s[i] for i in keep) for s in states]
            for key,v,x in zip(keys,w,f):
                sums[key]=sums.get(key,F(0))+v*x
                masses[key]=masses.get(key,F(0))+v
            return [sums[key]/masses[key] for key in keys]
        def pair(f,e):
            i,j=sorted(index[u] for u in probe(e))
            return [a-b-c+E(f) for a,b,c in zip(proj(f,[i,j]),proj(f,[i]),proj(f,[j]))]
        def K(e):
            # Z2 staples: repeated links cancel in relative word.
            x,i=e; st=staples(x,i)
            return [sum(F(1-hol(u^v,s),4) for u,v in combinations(st,2)) for s in states]
        marks={e:K(e) for e in affected}
        R={e:pair(marks[e],e) for e in B}
        for e in B:
            for f in affected:
                check(pair(marks[f],e)==(R[e] if e==f else [0]*len(states)))
            for f in B:
                if e!=f:
                    check(E([a*b for a,b in zip(R[e],R[f])])==0)
            for u in probe(e):
                check(proj(R[e],[i for i in range(len(I)) if i!=index[u]])==[0]*len(states))
        for _ in range(6):
            coeff={e:F(rng.randint(-4,4),3) for e in affected}
            f=[sum(coeff[e]*marks[e][j] for e in affected) for j in range(len(states))]
            r=[sum(coeff[e]*R[e][j] for e in B) for j in range(len(states))]
            check(E([x*x for x in r])==sum(coeff[e]**2*E([x*x for x in R[e]]) for e in B))
            check(E([x*y for x,y in zip(r,f)])==E([x*x for x in r]))
            check(E([x*x for x in f])-E(f)**2>=E([x*x for x in r]))
            g=[F(rng.randint(-3,3)) for s in states]
            # Normalized cube incidence on the conditional product fixture.
            n=2; energy=F(0)
            for o in sites:
                keep=[i for i,(x,_) in enumerate(I) if not all((x[j]-o[j])%6<n for j in range(3))]
                pg=proj(g,keep)
                energy+=E([(x-y)**2 for x,y in zip(g,pg)])/n**3
            check(E([x*y for x,y in zip(r,g)])**2<=E([x*x for x in r])*energy)
    print(f'{checks} exact assertions PASS')


if __name__=='__main__':
    run()
