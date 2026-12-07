from itertools import product
from random import Random
from collections import defaultdict
from sympy import Integer
S=(1,2)

def shift(mask,c):
    return frozenset((t-c)%3 for t in mask)

def norm(rows):
    groups=defaultdict(set)
    for a,B in rows:
        s=next((v for v in a if v),0)
        if not s:
            if 0 in B:return None
            continue
        a=tuple(s*v%3 for v in a)
        groups[a].update(s*v%3 for v in B)
    out=[]
    for a,B in groups.items():
        if sum(bool(v) for v in a)==1:B.discard(0)
        if B=={0,1,2} or (sum(bool(v) for v in a)==1 and B=={1,2}):return None
        if B:out.append((a,frozenset(B)))
    return out

def accept(rows,x):
    return rows is not None and all(sum(a*b for a,b in zip(v,x))%3 not in B for v,B in rows)

def restrict(rows,i,s):
    return None if rows is None else [(a[:i]+a[i+1:],shift(B,a[i]*s)) for a,B in rows]

checks=0
for bits in product((0,1),repeat=3):
    B=frozenset(i for i,v in enumerate(bits) if v)
    for c,d,t in product(range(3),repeat=3):
        assert (t in shift(shift(B,c),d))==((t+c+d)%3 in B)
        checks+=1
rng=Random(369103);restriction_checks=systems=0
for n in range(1,7):
    for _ in range(40):
        rows=[(tuple(rng.randrange(3) for _ in range(n)),frozenset(i for i in range(3) if rng.randrange(2))) for _ in range(rng.randrange(7))]
        nr=norm(rows);systems+=1
        for x in product(S,repeat=n):
            y=accept(rows,x);assert accept(nr,x)==y
            for i,s in enumerate(x):
                t=x[:i]+x[i+1:]
                assert accept(norm(restrict(rows,i,s)),t)==y
                if nr is not None:assert accept(norm(restrict(nr,i,s)),t)==y
                restriction_checks+=1

# Connected suffix, distinct complete future languages.
def suffix(a,b,w):
    return all((u+v+1)%3 for u,v in zip(a,b)) and all((u+v+t)%3 for u,v,t in zip(b,b[1:],w))
separations=0
for n in range(1,8):
    profiles=[]
    for a in product(S,repeat=n):
        profile=[]
        for i in range(n):
            b=tuple(1 if j==i else 2 for j in range(n))
            w=tuple(2 if u==v==1 else 1 for u,v in zip(b,b[1:]))
            assert all((u+v+t)%3 for u,v,t in zip(b,b[1:],w))
            profile.append(suffix(a,b,w))
        assert profile==[v==2 for v in a]
        profiles.append(tuple(profile))
    assert len(set(profiles))==2**n
    separations+=len(profiles)
for k in (2,4,8,16,32,64):
    assert Integer(2)*sum(int((a+b+1)%3!=0) for a,b in product(S,repeat=2))**k==2*3**k
print(dict(mask_composition=checks,systems=systems,restriction_checks=restriction_checks,distinct_profiles=separations,hub_counts=6,status='PASS'))
