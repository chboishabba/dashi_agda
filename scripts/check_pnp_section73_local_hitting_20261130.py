"""Scoped DFA local-support control; no work-tape or native kernel claim."""
from collections import Counter
from itertools import product
from random import Random
import json


def witness(delta, start, target, N):
    # R[t] is the set of states that reach target in exactly t bits.
    R, seen = [], {}; s = 1 << target; edges = 0
    while s not in seen:
        seen[s] = len(R); R.append(s)
        s = sum(1 << i for i, ab in enumerate(delta) if any(s >> j & 1 for j in ab))
        edges += 2 * len(delta)
    a, p = seen[s], len(R)-seen[s]
    def get(t): return R[t if t < len(R) else a+(t-a)%p]
    if not (get(N) >> start & 1): return None, edges
    q, rem, text, hit = start, N, [], {}; prefix = cycle = (); reps = 0
    while rem:
        key = (q,(rem-a)%p)
        if rem > a and not cycle:
            if key in hit:
                pos, old_rem = hit[key]; L = old_rem-rem
                assert L == len(text)-pos and L>0
                prefix, cycle = tuple(text[:pos]), tuple(text[pos:]); text = []
                extra = (rem-a)//L
                reps = 1+extra; rem -= extra*L
                # q and phase are unchanged after whole cycles.
                continue
            hit[key] = len(text),rem
        b = next(b for b in (0,1) if get(rem-1) >> delta[q][b] & 1)
        text.append(b); q = delta[q][b]; rem -= 1; edges += 2
    assert q == target
    return (prefix,cycle,reps,tuple(text)),edges


def at(rep,i):
    u,v,k,w=rep
    if i<len(u): return u[i]
    i-=len(u)
    if i<k*len(v): return v[i%len(v)]
    return w[i-k*len(v)]


def run(delta,start,bits):
    for b in bits: start=delta[start][b]
    return start


def counts(delta,start,N):
    mass=[0]*len(delta); mass[start]=1
    for _ in range(N):
        nxt=[0]*len(delta)
        for i,ab in enumerate(delta):
            for j in ab: nxt[j]+=mass[i]
        mass=nxt
    return mass


def main():
    rng=Random(369); C=Counter(); peak=0
    machines=list(product(tuple(product(range(2),repeat=2)),repeat=2))
    machines += [tuple(tuple(rng.randrange(q) for _ in range(2)) for _ in range(q)) for q in (3,4,5,6) for _ in range(16)]
    for delta in machines:
        for N in (1,2,4,8,16,32,128,1024):
            mass=counts(delta,0,N); assert sum(mass)==2**N
            if N<=8:
                brute=Counter(run(delta,0,b) for b in product((0,1),repeat=N))
                assert all(m==brute[t] for t,m in enumerate(mass)); C['brute_cases']+=1
            # Distribution on representatives has identical full terminal law.
            law=[0]*len(delta)
            for t,m in enumerate(mass):
                rep,cost=witness(delta,0,t,N); C['target_checks']+=1; C['compiler_edge_upper']+=cost
                assert (rep is not None)==bool(m)
                if rep is None: continue
                u,v,k,w=rep; assert len(u)+len(v)*k+len(w)==N
                q=run(delta,0,(at(rep,i) for i in range(N))); assert q==t
                law[q]+=m; C['reopened_bits']+=N; C['representatives']+=1
                peak=max(peak,len(u)+len(v)+len(w))
            assert law==mass; C['law_cases']+=1
    # Three-coordinate native-shaped signed ledger: zero is actual zero;
    # a shared transition can cancel mass only after exact destination join.
    for delta in product(tuple(product(range(3),repeat=2)),repeat=3):
        for signs in product((-1,0,1),repeat=3):
            for b in (0,1):
                p=[0]*3; n=[0]*3; direct=[0]*3
                for i,s in enumerate(signs):
                    j=delta[i][b]; p[j]+=max(s,0); n[j]+=max(-s,0); direct[j]+=s
                assert direct==[x-y for x,y in zip(p,n)] and sum(direct)==sum(signs)
                C['signed_triad_checks']+=1
    print(json.dumps(dict(C,peak_stored_word_symbols=peak,machines=len(machines)),sort_keys=True))


if __name__=='__main__': main()
