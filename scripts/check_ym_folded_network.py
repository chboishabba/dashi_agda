from collections import Counter
from itertools import product, combinations
from fractions import Fraction as Q
from random import Random

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

def edge(a,b):
    return tuple(sorted((a,b)))

def walk(a,b):
    x=list(a); out=[tuple(x)]
    for i in range(3):
        while x[i]!=b[i]:
            x[i]+=1 if b[i]>x[i] else -1
            out.append(tuple(x))
    return out

def rows(path):
    return [edge(a,b) for a,b in zip(path,path[1:])]

def in_box(x,box):
    return all(lo<=v<=hi for v,(lo,hi) in zip(x,box))

def all_edges(box):
    for x in product(*(range(lo,hi+1) for lo,hi in box)):
        for i,(_,hi) in enumerate(box):
            if x[i]<hi:
                y=list(x); y[i]+=1
                yield edge(x,tuple(y))

def rep(box,bad):
    coords=[]
    for i,(lo,hi) in enumerate(box):
        choices=[j for j in range(lo,hi+1) if not any(in_box(a,box) and in_box(b,box) and a[i]==b[i]==j for a,b in bad)]
        check(bool(choices)); coords.append(choices[0])
    return tuple(coords)

def bridge(left,right,i,bad):
    r=rep(left,bad); s=rep(right,bad)
    js=[j for j in range(3) if j!=i]
    for xy in product(*(range(left[j][0],left[j][1]+1) for j in js)):
        a=list(r); b=list(s)
        for j,k in zip(js,xy): a[j]=b[j]=k
        a,b=tuple(a),tuple(b)
        line=walk(a,b)
        if not set(rows(line))&bad:
            p=walk(r,a)+line[1:]+walk(b,s)[1:]
            check(p[0]==r and p[-1]==s)
            check(not set(rows(p))&bad)
            check(all(sum(abs(x-y) for x,y in zip(u,v))==1 for u,v in zip(p,p[1:])))
            return p
    raise AssertionError('no bridge')

rng=Random(399)
# Two adjacent rectangular blocks; at most 2K bad rows in their union.
for K in range(1,5):
    b=2*K+1
    for i in range(3):
        left=tuple((0,b-1) for _ in range(3))
        right=tuple((b,2*b) if j==i else (0,b-1) for j in range(3))
        whole=tuple((0,2*b) if j==i else (0,b-1) for j in range(3))
        candidates=list(all_edges(whole))
        for trial in range(30):
            bad=set(rng.sample(candidates,2*K))
            p=bridge(left,right,i,bad)
            check(len(p)-1<=12*b)
            # anchor route: select a line that reaches the upper side without a bad row.
            r=rep(left,bad); js=[j for j in range(3) if j!=i]
            found=False
            for xy in product(*(range(left[j][0],left[j][1]+1) for j in js)):
                a=list(r)
                for j,k in zip(js,xy): a[j]=k
                z=list(a); z[i]=left[i][1]+1
                p=walk(r,tuple(a))+walk(tuple(a),tuple(z))[1:]
                if not set(rows(p))&bad:
                    check(p[-1][i]==b); found=True; break
            check(found)

# Irregular sites always have a short path to a regular site or an upper anchor.
for n in product(range(1,9),repeat=3):
    for b in (2,3,5):
        thick=all(t-1>=b for t in n)
        for x in product(*(range(1,t+1) for t in n)):
            regular=thick and all(t>=2 for t in x)
            if regular: continue
            if not thick:
                j=next(j for j,t in enumerate(n) if t-1<b)
                y=list(x); y[j]=n[j]+1
            else:
                y=[max(2,t) for t in x]
            p=walk(x,tuple(y))
            check(len(p)-1<=max(3,b))
            check(p[-1][0]==n[0]+1 or p[-1][1]==n[1]+1 or p[-1][2]==n[2]+1 or (thick and all(t>=2 for t in p[-1])))

# Haar support uniqueness on literal endpoint cells: each active plaquette has
# a unique set of two or three eliminated links (original positive coordinates).
for lengths,planes in [((3,4,5,6),((0,),(0,1),(0,3),(0,2))),((4,4,4,4),((0,2),)*4),((5,5,5,5),((0,),(0,),(0,),(0,))),((4,5,6,3),((1,),(0,2),(0,3),(0,1)))]:
    sites=list(product(*(range(n) for n in lengths)))
    def shift(x,i):
        y=list(x); y[i]=(y[i]+1)%lengths[i]; return tuple(y)
    def sep(x): return any(x[i] in planes[i] for i in range(4))
    supports=Counter()
    for x in sites:
        for i,j in combinations(range(4),2):
            p=((x,i),(shift(x,i),j),(shift(x,j),i),(x,j))
            if not any(sep(a) and not sep(shift(a,k)) for a,k in p): continue
            s=frozenset((a,k) for a,k in p if not(sep(a) and sep(shift(a,k))))
            check(len(s) in (2,3)); supports[s]+=1
    check(all(v==1 for v in supports.values()))

# Exponential truncation / shell-budget algebra with exact rational decay.
for R in range(1,30):
    for n in range(1,50):
        partial=sum((Q(R+s,2**s) for s in range(n)),Q(0))
        check(partial<=2*R+2)
        check(Q(2**n)*Q(1,2**(2*n))<=Q(1,2**n))
print(f'{checks} exact assertions PASS')
