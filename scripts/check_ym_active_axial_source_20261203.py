"""Exact finite source-coordinate, marginal budget and support-time checks.
Q8 frozen-complement Wilson comparator, not continuous Haar or a gap proof.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

Q=tuple((s,a) for s in (1,-1) for a in range(4))
I=(1,0)
CROSS={(1,2):(1,3),(2,3):(1,1),(3,1):(1,2),(2,1):(-1,3),(3,2):(-1,1),(1,3):(-1,2)}

def mul(x,y):
    s,a=x;t,b=y
    if a==0:return s*t,b
    if b==0:return s*t,a
    if a==b:return -s*t,0
    u,c=CROSS[a,b];return s*t*u,c

def inv(x):return x if x[1]==0 else (-x[0],x[1])
def hol(path):
    out=I
    for x in path:out=mul(out,x)
    return out

def reopen(w,tail):return (mul(w,inv(hol(tail))),)+tuple(tail)
def step(x,i,S,d=1):return tuple((v+d*(j==i))%S for j,v in enumerate(x))
def face(x,i,j,S):return ((x,i),(step(x,i,S),j),(step(x,j,S),i),(x,j))
def trace(U,f):
    a,b,c,d=(U.get(e,I) for e in f)
    z=mul(mul(a,b),mul(inv(c),inv(d)))
    return z[0] if z[1]==0 else 0

def incident(e,S):
    x,i=e
    for j in range(4):
        if j==i:continue
        lo,hi=sorted((i,j))
        yield face(x,lo,hi,S)
        yield face(step(x,j,S,-1),lo,hi,S)

def axial(x,i,L,S):return tuple((step(x,i,S,t),i) for t in range(L))

def geometry(L,C):
    S=L*C;seen=set();count=0
    for y in product(range(C),repeat=4):
        x=tuple(L*a for a in y)
        for i in range(4):
            p=axial(x,i,L,S)
            assert len(set(p))==L and not seen.intersection(p);count+=2
            for t,(z,j) in enumerate(p):
                assert j==i and all(v%L==0 for k,v in enumerate(z) if k!=i);count+=1
                assert tuple(v//L for v in z)==y and z[i]%L==t;count+=1
            seen.update(p)
    assert len(seen)==4*C**4*L;count+=1
    return count,4*S**4-len(seen)

def marked_masses(L,reopened):
    S=2*L;x=(0,)*4
    paths=(axial(x,0,L,S),axial(x,1,L,S))
    active=set(paths[0]+paths[1]);faces=set().union(*(set(incident(e,S)) for e in active))
    F0=face(x,0,1,S);G0=face(step(x,0,S),0,1,S)
    sums=[0]*4;by_block={};checks=0
    # Vary the pivot and the second link of each selected path; retain
    # noncommuting frozen tails and the full affected Wilson face weight.
    frozen=tuple(Q[(3*t+2)%8] for t in range(2,L))
    for a,b,c,d in product(Q,repeat=4):
        tail0=(b,)+frozen;tail1=(d,)+tuple(reversed(frozen))
        if reopened:
            w=(a,c);p0=reopen(a,tail0);p1=reopen(c,tail1)
        else:
            p0=(a,)+tail0;p1=(c,)+tail1;w=(hol(p0),hol(p1))
        assert hol(p0)==w[0] and hol(p1)==w[1];checks+=2
        U=dict(zip(paths[0],p0));U.update(zip(paths[1],p1))
        weight=1<<(len(faces)+sum(trace(U,f) for f in faces))
        f,g=trace(U,F0),trace(U,G0)
        row=(weight,weight*f,weight*g,weight*f*g)
        dst=by_block.setdefault(w,[0]*4)
        for j,z in enumerate(row):sums[j]+=z;dst[j]+=z
    return sums,by_block,checks

def main():
    count=0;rng=Random(369)
    for L in (1,2,3,4,8,13,16):
        for C in (1,2,3):
            n,spectators=geometry(L,C);count+=n
            assert spectators==4*(L*C)**4-4*C**4*L;count+=1
        for _ in range(128):
            p=tuple(rng.choice(Q) for _ in range(L));w=hol(p)
            assert reopen(w,p[1:])==p;count+=1
            v=rng.choice(Q);assert hol(reopen(v,p[1:]))==v;count+=1
    for L in (2,3,13):
        a,b,n=marked_masses(L,False);c,d,m=marked_masses(L,True);count+=n+m
        assert a==c and b==d;count+=2
        assert a[0]>0 and all(abs(v)<=a[0] for v in a[1:]);count+=1
        print('L',L,'four raw masses agree for all 64 coarse pairs; spectators',geometry(L,2)[1],flush=True)
    # Reverse the physical history at a fixed reference scale. A lower
    # bound b on inverse-coupling increments is enough for a g^4 budget.
    for u0,b in product((F(1),F(2),F(5,3),F(8)),(F(1,16),F(1,3),F(2))):
        u=u0;total=F(0);drift=F(0)
        for j in range(1,65):
            nxt=u+b*(1+F(rng.randrange(5),4))
            assert nxt>=u0+b*j;count+=1
            total+=1/nxt**2;drift+=1/u-1/nxt
            assert total<=(1/u0-1/(u0+b*j))/b;count+=1
            assert drift==1/u0-1/nxt;count+=1
            assert total<=1/(b*u0);count+=1
            u=nxt
    # Actual temporal support interval separation need not equal the
    # translation parameter. A pair-specific lag pays the same rate.
    for a,b,c,d,t in product(range(4),repeat=5):
        if a>b or c>d:continue
        separation=min(abs(x-(y+t)) for x in range(a,b+1) for y in range(c,d+1))
        lag=max(0,b-c)
        assert separation>=max(0,t-lag);count+=1
        assert F(1,2)**separation<=2**lag*F(1,2)**t;count+=1
    # Degenerate zero-energy state is invisible to positive-subgap-only test.
    assert all(not (0<e<1) for e in (0,0,2));count+=1
    assert sum(e==0 for e in (0,0,2))==2;count+=1
    print('EXACT',count,'PASS; geometry, full four marked masses, UV budget, support-time lag and vacuum control',flush=True)

if __name__=='__main__':main()
