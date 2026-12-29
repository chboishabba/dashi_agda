"""Independent finite referee: signed SSP prefix observer + supplied H6 words.
No source guard admission or SSP-to-Heisenberg identification is inferred.
"""
from itertools import product
from random import Random
from math import prod

P=(2,3,5,7,11,13,17,19,23,29,31,41,47,59,71)
K=(46,20,9,6,2,3,1,1,1,1,1,1,1,1,1)
Z=(0,)*6
I=(Z,Z,0)

def dot(a,b): return sum(x*y for x,y in zip(a,b))%3
def add(a,b): return tuple((x+y)%3 for x,y in zip(a,b))
def mul(g,h):
    a,b,c=g; A,B,C=h
    return add(a,A),add(b,B),(c+C+dot(b,A))%3

def power(g,n):
    a,b,c=g
    return tuple(n*x%3 for x in a),tuple(n*x%3 for x in b),(n*c+n*(n-1)//2*dot(b,a))%3

def action(g,x,t):
    a,b,c=g
    return add(x,a),(t+c+dot(b,x))%3

def identity(): return ((0,0,0),)*15,I

def event(i,d,g): return tuple((d,min(0,d),max(0,d)) if j==i else (0,0,0) for j in range(15)),g

def join(s,t):
    a,g=s; b,h=t
    return tuple((d+D,min(l,d+L),max(u,d+U)) for (d,l,u),(D,L,U) in zip(a,b)),mul(g,h)

def repeat(s,n):
    if n==0:return identity()
    a,g=s
    return tuple((n*d,l+min(0,(n-1)*d),u+max(0,(n-1)*d)) for d,l,u in a),power(g,n)

def fold(w):
    s=identity()
    for i,d,g in w:s=join(s,event(i,d,g))
    return s

def key(e,u,p,k,L,U):
    if e+U<0:return ('pole',)
    if e+L>=k:return ('zero',)
    return ('live',e,u%p**(k-max(0,e+L)))

def obs(e,u,p,k,d,a):
    t=e+d
    return None if t<0 else pow(p,t,p**k)*u*a%(p**k)

def advance(q,p,k,L,U,d,a):
    if q[0]!='live':return q
    _,e,u=q
    return key(e+d,u*a,p,k,L,U)

def main():
    rng=Random(369); profile=trans=classes=0
    for p,k in ((2,1),(2,3),(3,2),(5,2),(7,1)):
        q=p**k; units=[u for u in range(1,q) if u%p]
        for L,U in product(range(-3,1),range(4)):
            # A prefix path visiting every shift in [L,U], not just extrema.
            ds=list(range(0,L-1,-1))+list(range(L+1,U+1))
            factors=[rng.choice(units) for _ in ds]; factors[0]=1
            fwd,rev={},{}
            for e,u in product(range(-U-2,k-L+3),units):
                a=key(e,u,p,k,L,U); b=tuple(obs(e,u,p,k,d,c) for d,c in zip(ds,factors))
                assert fwd.setdefault(a,b)==b and rev.setdefault(b,a)==a;profile+=1
            assert len(fwd)==1+(U-L+1)*(q-q//p)+q//p;classes+=len(fwd)
        for L,U,d in product(range(-3,1),range(4),(-1,0,1)):
            A=min(0,d+L);B=max(0,d+U)
            for e,u in product(range(-B-2,k-A+3),units):
                a=key(e,u,p,k,A,B);m=rng.choice(units)
                assert advance(a,p,k,L,U,d,m)==key(e+d,u*m,p,k,L,U);trans+=1
    summaries=actions=lanes=0
    def group():return tuple(rng.randrange(3) for _ in Z),tuple(rng.randrange(3) for _ in Z),rng.randrange(3)
    for _ in range(256):
        w=[(rng.randrange(15),rng.choice((-1,0,1)),group()) for _ in range(rng.randrange(1,25))]
        j=rng.randrange(len(w)+1);s=fold(w);assert s==join(fold(w[:j]),fold(w[j:]));summaries+=1
        n=rng.randrange(8);r=repeat(s,n);assert r==fold(w*n);summaries+=1
        v=[0]*15;lo=v.copy();hi=v.copy()
        for i,d,g in w*n:v[i]+=d;lo[i]=min(lo[i],v[i]);hi[i]=max(hi[i],v[i])
        assert r[0]==tuple(zip(v,lo,hi));lanes+=15
        x=tuple(rng.randrange(3) for _ in Z);t=rng.randrange(3);y,z=x,t
        for _,_,g in reversed(w*n):y,z=action(g,y,z)
        assert action(r[1],x,t)==(y,z);actions+=1
        huge=2**1024+7;R=repeat(s,huge)
        assert R==join(repeat(s,huge-1),s);summaries+=1
    # Two explicitly labelled events: equal arithmetic, unequal central phase.
    a=(1,0,0,0,0,0);T=(a,Z,0);M=(Z,a,0)
    w=[(0,1,T),(1,1,M)];s=fold(w);t=fold(w[::-1]);assert tuple(z[0] for z in s[0])==tuple(z[0] for z in t[0])
    assert s[1][:2]==t[1][:2] and s[1][2]!=t[1][2]
    assert action(s[1],Z,0)!=action(t[1],Z,0)
    # Same endpoint, different prefix demand: +^32 -^32 vs -^32 +^32.
    p,k,e,u=3,20,25,1
    assert key(e,u,p,k,0,32)==('zero',)
    assert key(e,u,p,k,-32,0)==('live',25,1)
    # Every SSP modulus: verify direct requested precision against full unit.
    precision=0
    for _ in range(256):
        v=[rng.randrange(-60,61) for _ in P]
        L,U=-rng.randrange(40),rng.randrange(40)
        for i,(p,k) in enumerate(zip(P,K)):
            e=v[i];q=p**k
            full=prod(pow(r,d,q) for j,(r,d) in enumerate(zip(P,v)) if i!=j)%q
            if e+U<0:direct=('pole',)
            elif e+L>=k:direct=('zero',)
            else:
                m=k-max(0,e+L);mod=p**m
                direct=('live',e,prod(pow(r,d,mod) for j,(r,d) in enumerate(zip(P,v)) if i!=j)%mod)
            assert direct==key(e,full,p,k,L,U);precision+=1
    print(f'profiles={profile} classes={classes} transitions={trans} summaries={summaries} actions={actions} extrema_lanes={lanes} precision={precision} huge_repeat_bits=1025')

if __name__=='__main__':main()
