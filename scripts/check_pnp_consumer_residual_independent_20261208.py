from itertools import product
from random import Random
from collections import defaultdict
from sympy import Matrix

# Independent exhaustive suffix semantics, not the JavaScript memoizer.
S=(1,2)
def canonical(rows,p,j):
    groups=defaultdict(set)
    for a in rows:
        u=sum(x*y for x,y in zip(a[:j],p))%3
        tail=a[j:]
        s=next((v for v in tail if v),0)
        if not s:
            if not u:return None
            continue
        t=tuple(s*v%3 for v in tail)
        groups[t].add(-s*u%3)
    for t,ban in groups.items():
        if sum(bool(v) for v in t)==1:ban.discard(0)
        if len(ban)==3 or (sum(bool(v) for v in t)==1 and ban=={1,2}):return None
    return tuple(sorted((t,tuple(sorted(b))) for t,b in groups.items() if b))

def accepts(rows,x):return all(sum(a*b for a,b in zip(r,x))%3 for r in rows)

def run():
    rng=Random(369102);cases=prefixes=suffixes=collisions=0
    for d in range(1,7):
        for _ in range(35):
            rows=[tuple(rng.randrange(3) for _ in range(d)) for _ in range(rng.randrange(6))]
            for j in range(d+1):
                seen={}
                for p in product(S,repeat=j):
                    key=canonical(rows,p,j)
                    out=tuple(accepts(rows,p+t) for t in product(S,repeat=d-j))
                    if key is None:assert not any(out)
                    if key in seen:assert out==seen[key];collisions+=1
                    else:seen[key]=out
                    prefixes+=1;suffixes+=len(out)
            cases+=1
    labels={0:'zero',1:'zeta',2:'zetaSquared'}
    reflect={'zero':'zero','zeta':'zetaSquared','zetaSquared':'zeta'}
    for x in range(3):
        assert (x!=0)==(labels[x]!='zero')
        assert labels[-x%3]==reflect[labels[x]]
    for s,p,t in product(S,range(3),range(3)):
        assert ((p+s*t)%3!=0)==(t!=(-s*p)%3)
    T=Matrix([[1,1],[1,0]])
    expected={4:16,8:110,12:754,16:5168}
    for d,v in expected.items():
        assert 2*(Matrix([[1,1]])*T**(d-1)*Matrix([1,1]))[0]==v
        if d<=12:
            assert sum(all((a+b+z)%3 for a,b in zip(x,x[1:])) for x in product(S,repeat=d) for z in S)==v
    print(dict(cases=cases,prefixes=prefixes,suffix_comparisons=suffixes,collisions=collisions,phase=3,scalar=18,path=4,status='PASS'))

if __name__=='__main__':run()
