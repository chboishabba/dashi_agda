"""Bounded exact ESOP and reverse CA controls; no universal complexity claim."""
from collections import Counter, deque
from itertools import product, combinations
from random import Random
import json
from sympy import symbols, SOPform, And, Or, Not
from sympy.logic.inference import satisfiable


def masks(n):
    ts = list(product((-1, 0, 1), repeat=n))
    return {t: sum(1 << x for x in range(1 << n)
                   if all(v == 0 or v == 2*((x >> j)&1)-1 for j,v in enumerate(t))) for t in ts}


def esop(n, rng):
    M = masks(n); V = list(M.values()); N = 1 << n
    dist = [-1]*(1 << N); dist[0] = 0; q = deque([0])
    while q:
        f = q.popleft()
        for v in V:
            g = f ^ v
            if dist[g] < 0: dist[g] = dist[f]+1; q.append(g)
    assert min(dist) == 0
    rel = []
    for t,v in M.items():
        for j,a in enumerate(t):
            if a == 0:
                u = t[:j]+(-1,)+t[j+1:]; w = t[:j]+(1,)+t[j+1:]
                assert v == M[u]^M[w] and not M[u]&M[w]
                rel.append(frozenset((v,M[u],M[w])))
    def reduce_cover(f):
        S = {1 << x for x in range(N) if f >> x & 1}
        while True:
            r = next((r for r in rel if len(S&r)>=2), None)
            if r is None: return S
            S ^= r
    def dyadic(f,lo,size):
        k = ((1 << size)-1)<<lo; g = f&k
        if not g: return 0
        if g == k: return 1
        return dyadic(f,lo,size//2)+dyadic(f,lo+size//2,size//2)
    F = list(range(1 << N)) if n==3 else rng.sample(range(1 << N),256)
    X = symbols('x:'+str(n)); C = Counter(); example = None
    for f in F:
        S = reduce_cover(f); value = 0
        for v in S: value ^= v
        assert value == f and len(S)>=dist[f]
        a = SOPform(X, [[(x>>j)&1 for j in range(n)] for x in range(N) if f>>x&1])
        sop = 0 if a == False else len(a.args) if a.func == Or else 1
        for x in range(N): assert bool(a.subs(dict(zip(X,[(x>>j)&1 for j in range(n)])))) == bool(f>>x&1)
        d = dyadic(f,0,N); assert d>=dist[f]
        C.update(functions=1,optimal_terms=dist[f],greedy_terms=len(S),dyadic_terms=d,sop_terms=sop,
                 greedy_suboptimal=int(len(S)>dist[f]))
        if len(S)>dist[f] and (example is None or len(S)-dist[f]>example['gap']):
            example=dict(f=f,greedy=len(S),optimal=dist[f],gap=len(S)-dist[f])
    parity = sum(1<<x for x in range(N) if x.bit_count()%2)
    assert dist[parity]<=n
    return dict(n=n,all_distance_states=len(dist),hist=dict(Counter(dist)),stats=dict(C),example=example,
                parity=dict(esop=dist[parity],sop=1<<(n-1),B2_xor_gates=n-1))


def rule(kind, bits):
    if kind=='life': return int(sum(bits)-bits[4]==3 or (bits[4] and sum(bits)-bits[4]==2))
    a,b,c=bits
    return (int('01101110'[7-(4*a+2*b+c)]) if kind=='110' else a^c)


def offsets(kind):
    return tuple(product((-1,0,1),(-1,0,1))) if kind=='life' else ((-1,0),(0,0),(1,0))


def evolve(kind, W,H,T,initial):
    z={(0,x,y):initial[x*H+y] for x in range(W) for y in range(H)}
    for t in range(T):
        for x,y in product(range(W),range(H)):
            z[t+1,x,y]=rule(kind,tuple(z.get((t,x+dx,y+dy),0) for dx,dy in offsets(kind)))
    return z


def frontier(kind,W,H,T,pins,cap=200000):
    B=H*(T+1); C=Counter(); zero=0
    def bit(c,t,y): return (c>>(t*H+y))&1 if 0<=y<H else 0
    allowed=[[c for c in range(1<<B) if all(bit(c,t,y)==v for (t,j,y),v in pins.items() if j==x)] for x in range(W)]
    def compatible(a,b,c):
        return all(bit(b,t+1,y)==rule(kind,tuple(bit((a,b,c)[dx+1],t,y+dy) for dx,dy in offsets(kind)))
                   for t,y in product(range(T),range(H)))
    states={(zero,b):(1,(b,)) for b in allowed[0]}; C['peak']=len(states)
    for x in range(W):
        nxt={}
        for (a,b),(mass,path) in states.items():
            for c in allowed[x+1] if x+1<W else (zero,):
                C['probes']+=1
                if C['probes']>cap: return None,None,dict(C)
                if not compatible(a,b,c): continue
                key=(b,c); old=nxt.get(key,(0,path+(c,)))
                nxt[key]=(old[0]+mass,old[1]); C['accepted_edges']+=1
        states=nxt; C['peak']=max(C['peak'],len(states))
    mass=sum(a for a,_ in states.values())
    if not mass:return 0,None,dict(C)
    path=next(iter(states.values()))[1]
    return mass,tuple(bit(path[x],0,y) for x,y in product(range(W),range(H))),dict(C)


def sat(kind,W,H,T,pins):
    keys=list(product(range(T+1),range(W),range(H))); vs=dict(zip(keys,symbols('v:'+str(len(keys))))); clauses=[]
    for k,b in pins.items():clauses.append(vs[k] if b else Not(vs[k]))
    for t,x,y in product(range(T),range(W),range(H)):
        loc=[vs.get((t,x+dx,y+dy)) for dx,dy in offsets(kind)]
        out=vs[t+1,x,y]
        for pattern in product(range(2),repeat=len(loc)):
            if any(v is None and b for v,b in zip(loc,pattern)):continue
            clauses.append(Or(*( [Not(v) if b else v for v,b in zip(loc,pattern) if v is not None]+[out if rule(kind,pattern) else Not(out)] )))
    ans=satisfiable(And(*clauses),algorithm='dpll2')
    if ans is False:return None,len(clauses)
    return tuple(int(bool(ans.get(vs[0,x,y],False))) for x,y in product(range(W),range(H))),len(clauses)


def campaign():
    rng=Random(369); E=[esop(n,rng) for n in (3,4)]; rows=[]
    for kind,W,H,T in [('90',7,1,2),('110',7,1,1),('110',7,1,3),('life',3,3,1),('life',3,2,2)]:
        C=Counter()
        for i in range(16):
            z=evolve(kind,W,H,T,tuple(rng.randrange(2) for _ in range(W*H)))
            pins={k:v for k,v in z.items() if (k[0]==0 and rng.random()<.3) or (k[0]==T and rng.random()<.85)}
            if i%2: pins.update({k:rng.randrange(2) for k in pins if k[0]==T})
            truth=sum(all(h[k]==v for k,v in pins.items()) for initial in product(range(2),repeat=W*H) for h in [evolve(kind,W,H,T,initial)])
            m,w,c=frontier(kind,W,H,T,pins); a,nc=sat(kind,W,H,T,pins)
            assert (a is not None)==bool(truth)
            if m is None:C['refused']+=1
            else:
                assert m==truth; C['exact']+=1
                assert (w is not None)==bool(truth)
            for witness in (a,w):
                if witness is not None:
                    h=evolve(kind,W,H,T,witness); assert all(h[k]==v for k,v in pins.items()); C['witnesses']+=1
            C['sat']+=bool(truth);C['unsat']+=not truth;C['probes']+=c['probes'];C['peak']=max(C['peak'],c['peak']);C['clauses']+=nc
        rows.append(dict(kind=kind,W=W,H=H,T=T,stats=dict(C)))
    return dict(status='PASS',esop=E,ca=rows,scope='finite fixed-zero boundaries; exact ESOP cube count, SOP baseline, frontier history counts vs independent SAT and brute force')

if __name__=='__main__':print(json.dumps(campaign(),indent=2))
