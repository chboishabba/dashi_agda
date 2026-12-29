"""Finite audit of original DASHI cube, face sheets, projective axes and C3 relative frames."""
from itertools import product, permutations, combinations
from math import comb
from collections import Counter
import json

C=Counter()
def ok(name, v):
    assert v, name
    C[name]+=1

def words(n): return list(product((-1,0,1),repeat=n))
def neg(x): return tuple(-v for v in x)
def canon(x): return neg(x) if next((v for v in x if v),1)<0 else x
def rank(x): return sum(v!=0 for v in x)
def adj(x,y): return sum(abs(a-b) for a,b in zip(x,y))==1
def rot(x,k=1):
    k%=len(x);return x[-k:]+x[:-k] if k else x

def gauss(n,k):
    a=b=1
    for i in range(k): a*=3**(n-i)-1;b*=3**(k-i)-1
    return a//b

def rref_count(n,k):
    return sum(3**sum(j>p for p in piv for j in range(n) if j not in piv) for piv in combinations(range(n),k))

def main():
    for n in range(1,10):
        w=words(n); counts=Counter(x.count(0) for x in w); q=Counter(x.count(0) for x in set(map(canon,w)))
        f=[2**(n-k)*comb(n,k) for k in range(n+1)]
        ok('cubical polynomial coefficients',list(counts[k] for k in range(n+1))==f)
        ok('antipodal face coefficients',list(q[k] for k in range(n+1))==[v//2 for v in f[:-1]]+[1])
        ok('Euler solid and projective boundary',sum((-1)**k*v for k,v in enumerate(f))==1 and sum((-1)**k*(v//2) for k,v in enumerate(f[:-1]))==(1-(-1)**n)//2)
        ok('core shell',sum(q.values())==(3**n+1)//2 and q[0]==2**(n-1))
        for k in range(n+1): ok('Gaussian/RREF counts',gauss(n,k)==rref_count(n,k))
        cross=[2**(k+1)*comb(n,k+1) for k in range(n)]+[1]
        simp=[comb(n+1,k+1) for k in range(n+1)]
        ok('cross dual and simplex',cross==f[-2::-1]+[1] and sum(cross)==3**n and sum(simp)==2**(n+1)-1)
    w=words(3); axes=sorted(set(map(canon,w))-{(0,0,0)})
    E={frozenset((x,y)) for x,y in combinations(w,2) if adj(x,y)}
    Q={frozenset(map(canon,e)) for e in E}
    ok('native edge counts',(len(E),len(Q))==(54,27))
    ok('quotient shell graph',Counter(tuple(sorted(map(rank,e))) for e in Q)=={(0,1):3,(1,2):12,(2,3):12})
    ok('projective incidence',sum(sum(a*b for a,b in zip(x,y))%3==0 for x,y in product(axes,repeat=2))==52)
    flags=[(a,x) for x in w for a in range(3) if x[a]]
    def edge(f):
        a,x=f;y=list(x);y[a]=0;return frozenset((x,tuple(y)))
    def flag(e):
        x,y=e;a=next(i for i in range(3) if x[i]!=y[i]);return a,x if x[a] else y
    def R(f,k=1): a,x=f;return (a+k)%3,rot(x,k)
    ok('actual face flags',len(flags)==54 and Counter(rank(x) for a,x in flags)=={1:6,2:24,3:24})
    for f in flags:
        e=edge(f);ok('flag to native edge inverse',flag(e)==f and e in E)
        ok('edge rotation commutes',edge(R(f))==frozenset(rot(x) for x in e))
        ok('free flag C3',R(f)!=f and R(f,3)==f)
    for e in E: ok('native edge to flag inverse',edge(flag(e))==e)
    shell=[x for x in w if 1<=rank(x)<=2];core=[x for x in w if rank(x) in (0,3)]
    ok('shell and core C3 trace',(len(shell),sum(rot(x)==x for x in shell),len(core),sum(rot(x)==x for x in core))==(18,0,9,3))
    corners=[x for x in axes if rank(x)==3]; S=set(); full=set(); kernel=[]
    for p,s in product(permutations(range(3)),product((-1,1),repeat=3)):
        def act(x):return tuple(s[i]*x[p[i]] for i in range(3))
        perm=tuple(corners.index(canon(act(x))) for x in corners);full.add(perm)
        parity=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        if parity*s[0]*s[1]*s[2]==1:S.add(perm)
        if perm==tuple(range(4)):kernel.append((p,s))
        for e in E: ok('cubic symmetry native adjacency',frozenset(act(x) for x in e) in E)
        for x in axes:ok('cubic support and antipode',rank(act(x))==rank(x) and act(neg(x))==neg(act(x)))
    ok('S4 and central kernel',len(S)==len(full)==24 and set(kernel)=={((0,1,2),(1,1,1)),((0,1,2),(-1,-1,-1))})
    # Moving role frame: take diagonal quotient of role x native flag.
    relative=lambda r,f:R(f,-r)
    fibers=Counter(relative(r,f) for r,f in product(range(3),flags))
    ok('relative quotient count',len(fibers)==54 and set(fibers.values())=={3})
    for r,f in product(range(3),flags):
        ok('relative C3 invariant',relative((r+1)%3,R(f))==relative(r,f))
        ok('relative reconstruction',R(relative(r,f),r)==f)
    # Same orbit iff same relative flag, no extra identifications.
    for r,f in product(range(3),flags):
        for s,g in product(range(3),flags):
            ok('relative exact orbit fibre',(relative(r,f)==relative(s,g))==(g==R(f,s-r)))
    print(json.dumps({'total':sum(C.values()),'checks':dict(C),'rank5':[gauss(5,k) for k in range(6)],'cube':{'native':len(E),'quotient':len(Q),'flags':len(flags),'rotations':len(S),'relative':len(fibers)}},indent=2))
if __name__=='__main__':main()
