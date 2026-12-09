"""Exact B2 short-query merge: SAT counterexamples and finite CEGIS, no free oracle."""
from itertools import product
from collections import Counter
from math import prod
import json
from sympy import Symbol, And, Or, Not, true, false
from sympy.logic.inference import satisfiable


def evaluate(n, code, x):
    gates, out = code
    v = [0, 1] + [(x >> j) & 1 for j in range(n)]
    for a, b, op in gates:
        v.append((op >> (2*v[a]+v[b])) & 1)
    return v[out]


def prefix_cubes(n, k):
    assert 0 <= k <= 1 << n
    if k == 1 << n:
        return [(0, 0)]
    return [(((1 << n)-1) ^ ((1 << j)-1), k & ~((1 << (j+1))-1))
            for j in reversed(range(n)) if k >> j & 1]


class CNF:
    def __init__(self):
        self.size = 0
        self.clauses = []
        self.zero, self.one = self.var(), self.var()
        self.add(-self.zero); self.add(self.one)

    def var(self):
        self.size += 1
        return self.size

    def add(self, *lits):
        self.clauses.append(lits)

    def exactly_one(self, vs):
        self.add(*vs)
        for i, a in enumerate(vs):
            for b in vs[i+1:]: self.add(-a, -b)

    def equal(self, a, b, guard=None):
        g = () if guard is None else (-guard,)
        self.add(*g, -a, b); self.add(*g, a, -b)

    def gate(self, a, b, op, y=None, guard=None):
        if y is None: y = self.var()
        g = () if guard is None else (-guard,)
        for i, j in product(range(2), repeat=2):
            self.add(*g, -a if i else a, -b if j else b,
                     y if op >> (2*i+j) & 1 else -y)
        return y

    def solve(self, stats):
        stats['sat_calls'] += 1
        stats['cnf_variables'] += self.size
        stats['cnf_clauses'] += len(self.clauses)
        v = [None]+[Symbol('v'+str(i)) for i in range(1, self.size+1)]
        f = And(*(Or(*(v[i] if i>0 else Not(v[-i]) for i in c)) for c in self.clauses))
        ans = satisfiable(f, algorithm='dpll2')
        if ans is False: return None
        model = [False]+[bool(ans.get(s, False)) for s in v[1:]]
        assert all(any(model[i] if i>0 else not model[-i] for i in c) for c in self.clauses)
        return model


def prefix_counterexample(n, old, new, k, stats):
    """Return an actual old-prefix mismatch or None; CNF size O(n+s)."""
    c = CNF(); xs = [c.var() for _ in range(n)]
    def wire(code):
        gates, out = code; vs = [c.zero,c.one]+xs
        for a,b,op in gates: vs.append(c.gate(vs[a],vs[b],op))
        return vs[out]
    left, right = wire(old), wire(new)
    less = c.one if k == 1<<n else c.zero
    if k != 1<<n:
        for j,x in enumerate(xs):
            less = c.gate(x, less, 11 if k>>j&1 else 2)
    c.add(less); c.add(left,right); c.add(-left,-right)
    ans = c.solve(stats)
    if ans is None: return None
    x = sum(int(ans[v])<<j for j,v in enumerate(xs))
    assert x<k and evaluate(n,old,x)!=evaluate(n,new,x)
    return x


def synthesize(n, s, samples, stats):
    """Unknown B2 wiring and op shared across every sample; exactly s gates, unused allowed."""
    c = CNF(); choices=[]
    for g in range(s):
        a=[c.var() for _ in range(n+2+g)]; b=[c.var() for _ in a]; o=[c.var() for _ in range(16)]
        for v in (a,b,o):c.exactly_one(v)
        choices.append((a,b,o))
    out=[c.var() for _ in range(n+2+s)];c.exactly_one(out)
    for x,bit in sorted(samples.items()):
        vs=[c.zero,c.one]+[c.one if x>>j&1 else c.zero for j in range(n)]
        for A,B,O in choices:
            a,b,y=c.var(),c.var(),c.var()
            for i,w in enumerate(vs):c.equal(a,w,A[i]);c.equal(b,w,B[i])
            for op,guard in enumerate(O):c.gate(a,b,op,y,guard)
            vs.append(y)
        for i,w in enumerate(vs):c.add(-out[i],w if bit else -w)
    ans=c.solve(stats)
    if ans is None:return None
    pick=lambda vs:next(i for i,v in enumerate(vs) if ans[v])
    code=(tuple((pick(a),pick(b),pick(o)) for a,b,o in choices),pick(out))
    assert all(evaluate(n,code,x)==bit for x,bit in samples.items())
    return code


def merge(n,s,old,k,bits,stats):
    """Exact finite CEGIS. No polynomial bound on iterations or SAT work."""
    assert 0<=k<=k+len(bits)<=1<<n and len(old[0])<=s
    samples={k+j:bit for j,bit in enumerate(bits)}; trace=[]
    while True:
        stats['synthesis_rounds']+=1
        code=synthesize(n,s,samples,stats)
        if code is None:return None,trace
        x=prefix_counterexample(n,old,code,k,stats)
        if x is None:return code,trace
        assert x not in samples
        samples[x]=evaluate(n,old,x);trace.append(x);stats['refinements']+=1


def family(n,s):
    """Independent exact enumeration for small acceptance, not used by CEGIS."""
    N=1<<n; v=[0,(1<<N)-1]+[sum(((x>>j)&1)<<x for x in range(N)) for j in range(n)]
    F={}
    def visit(v,g):
        for i,y in enumerate(v):F.setdefault(y,(g,i))
        if len(g)==s:return
        for a,b,op in product(range(len(v)),range(len(v)),range(16)):
            z=sum(((op>>(2*((v[a]>>x)&1)+((v[b]>>x)&1)))&1)<<x for x in range(N))
            visit(v+[z],g+((a,b,op),))
    visit(v,());return F


def campaign():
    C=Counter(); examples=[]
    for n in range(1,9):
        for k in range((1<<n)+1):
            cubes=prefix_cubes(n,k)
            assert len(cubes)<=n or k==1<<n
            for x in range(1<<n):
                assert sum((x&m)==v for m,v in cubes)==int(x<k); C['cover_checks']+=1
    # Actual B2 witnesses, independent exact family and solver result cross-checks.
    for n,s in ((1,0),(1,1),(2,0),(2,1),(3,1),(3,2)):
        F=family(n,s); N=1<<n
        assert len(F)==((3,4,4),(4,16,16),(5,38,152))[n-1][s]
        for j,(y,old) in enumerate(F.items()):
            if j>=min(6,len(F)):break
            for k in (0,N//2,N-1,N):
                bits=() if k==N else ((y>>k&1)^1,)
                code,trace=merge(n,s,old,k,bits,C)
                mask=(1<<k)-1; target=(y&mask)+sum(b<<(k+i) for i,b in enumerate(bits))
                cmask=(1<<(k+len(bits)))-1
                expected=any(f&cmask==target for f in F)
                assert (code is not None)==expected
                if code is not None:assert all(evaluate(n,code,x)==(target>>x&1) for x in range(k+len(bits)))
                C['merge_checks']+=1;C['merge_yes']+=expected
                if trace:examples.append(dict(n=n,s=s,k=k,old=y,block=list(bits),refinements=trace,success=expected))
    # Succinct verification control at N far beyond the small enumeration.
    for n in (4,8,12,16,20):
        N=1<<n; zero=((),0); f=(((2,2,3),),n+2)
        for k in (0,1,N//2,N):
            x=prefix_counterexample(n,zero,f,k,C)
            assert (x is None)==(k==0);C['large_prefix_checks']+=1
    return dict(status='PASS',stats=dict(C),examples=sorted(examples,key=lambda e:len(e['refinements']),reverse=True)[:8],
                scope='Exact finite SAT/CEGIS, no uniform polynomial solver or physical time bound')

if __name__=='__main__': print(json.dumps(campaign(),indent=2))
