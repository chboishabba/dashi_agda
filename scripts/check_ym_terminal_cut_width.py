#!/usr/bin/env python3
"""Literal Wilson sheet and exact disjoint-cut width controls (not ensemble tests)."""
from fractions import Fraction as F
from itertools import product
from random import Random


def check_sheet(b, nt, ny):
    # Spatial direction 1, x1=0, x3=1; time and x2 vary.
    # Ordered coordinate forest: a direction-i internal edge is a tree edge
    # precisely when every later coordinate is zero. Additional bridges
    # only fix seam links, not these internal direction-1 links.
    def step(x,i): return tuple(v+(j==i) for j,v in enumerate(x))
    def link(t,y): return ((t,0,y,1),1)
    def face(x,i,j): return {(x,i),(step(x,i),j),(step(x,j),i),(x,j)}
    count=0
    for t,y in product(range(nt),range(ny)):
        x,i=link(t,y);r=tuple(v%b for v in x)
        assert r[i]<b-1 and any(r[j] for j in range(i+1,4));count+=1
        for j,ok,other in ((0,t+1<nt,link(t+1,y)),(2,y+1<ny,link(t,y+1))):
            if ok:
                assert {link(t,y),other}<=face(x,min(i,j),max(i,j));count+=1
    # A nonzero actual two-copy pair Walsh coefficient on a literal face.
    # Unit circle quaternions: opposite parallel link orientation in the face.
    a,c=F(3,5),F(4,5);d,e=F(5,13),F(12,13)
    vals={(s,t):2*(a*d+s*t*c*e) for s,t in product((-1,1),repeat=2)}
    assert sum(s*t*v for (s,t),v in vals.items())/4==2*c*e!=0;count+=1
    # Common opposite link yields a singleton odd coefficient of Delta s.
    diff={s:-2*s*c*e for s in (-1,1)}
    assert sum(s*v for s,v in diff.items())/2==-2*c*e!=0;count+=1
    return count


def verify(labels, m, M, R):
    # Coordinates (t,y), -R<=y<=R. Each edge changes at most one cut bit.
    # Full source/exterior switch condition at (0,0),(M,0).
    assert labels[0,0]==(1<<m)-1 and labels[M,0]==0
    widths=[0]*m
    for t,y in labels:
        for u in ((t+1,y),(t,y+1)):
            if u in labels:
                d=labels[t,y]^labels[u]
                assert d.bit_count()<=1
                if d:widths[d.bit_length()-1]+=1
    checks=0
    # Every subset (the j narrowest suffices for the sorted-width theorem).
    for j in range(1,m+1):
        order=sorted(range(m),key=lambda i:widths[i])[:j]
        mask=sum(1<<i for i in order);r=min(j//4,R)
        lower=(2*r+1)*(j-2*r)
        actual=sum(widths[i] for i in order)
        assert actual>=lower;checks+=1
        assert j*widths[order[-1]]>=lower;checks+=1
        for y in range(-r,r+1):
            hd=((labels[0,y]^labels[M,y])&mask).bit_count()
            assert hd>=j-2*abs(y);checks+=1
            n=sum(bool((labels[t,y]^labels[t+1,y])&mask) for t in range(M))
            assert n>=hd;checks+=1
    return checks,widths


def main():
    sheet=sum(check_sheet(b,nt,ny) for b in (2,3,4,5) for nt in (5,9,17) for ny in (5,9,17))
    checks=0;cases=0;rng=Random(369)
    for m in range(1,17):
        for R in (1,2,4,8):
            M=2*m+2
            # Assign nested switch bits to radial levels, with plateau gaps.
            # Any integer 1-Lipschitz height on sheet yields disjoint cut sets.
            for k in range(10):
                levels=sorted(rng.sample(range(1,M+1),m))
                mode=k%3
                labels={}
                for t,y in product(range(M+1),range(-R,R+1)):
                    h=t if mode==0 else min(M,t+abs(y)) if mode==1 else max(0,t-abs(y))
                    labels[t,y]=sum(1<<i for i,L in enumerate(levels) if h<L)
                n,w=verify(labels,m,M,R);checks+=n;cases+=1
    # Exhaustive small nonnested two-bit labelings, including nonmonotone cuts.
    m=2;M=2;R=1;points=list(product(range(M+1),range(-R,R+1)))
    free=[p for p in points if p not in ((0,0),(M,0))];accepted=0
    for values in product(range(4),repeat=len(free)):
        x={(0,0):3,(M,0):0,**dict(zip(free,values))}
        if any((x[p]^x[q]).bit_count()>1 for p in points for q in ((p[0]+1,p[1]),(p[0],p[1]+1)) if q in x):continue
        n,w=verify(x,m,M,R);checks+=n;accepted+=1
    print(f'{sheet} literal sheet/trace controls; {checks} exact width controls; {cases} layered and {accepted} exhaustive nonnested-admitted fixtures PASS')

if __name__=='__main__':main()
