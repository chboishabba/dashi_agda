#!/usr/bin/env python3
"""TG110: exact finite wall-score/replica and physical-loss controls.
These are product Markov and combinatorial fixtures, not Wilson integration.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def add(a,b): return (a[0]+b[0],a[1]+b[1])
def scale(a,b): return (a*b[0],a*b[1])
def norm(a): return a[0]**2-a[0]*a[1]+a[1]**2
Z=((1,0),(0,1),(-1,-1))


def run():
    states=list(product((0,1),repeat=3)); n=len(states)
    pairs=list(product(range(n),repeat=2)); count=0
    rng=Random(110)
    for ls in ((Q(1,2),Q(2,3),Q(3,4)),(Q(0),Q(1,3),Q(99,100)),(Q(1),Q(1,2),Q(1,4))):
        def prob(x,y):
            r=Q(1,n)
            for a,b,l in zip(states[x],states[y],ls): r*= (1+l if a==b else 1-l)/2
            return r
        p={xy:prob(*xy) for xy in pairs}; pairs0=[xy for xy in pairs if p[xy]]
        assert sum(p.values())==1; count+=1
        chars=[[(-1)**sum(a*b for a,b in zip(s,states[x])) for x in range(n)] for s in states]
        eigen=[prodq(l for a,l in zip(s,ls) if a) for s in states]
        def dot(f,g): return sum(a*b for a,b in zip(f,g))/n
        def pathdot(f,g): return sum(p[xy]*f[xy]*g[xy] for xy in pairs0)
        def lift(f): return {xy:f[xy[0]] for xy in pairs0}
        def central(f): return [n*sum(p[x,y]*f[x,y] for y in range(n) if p[x,y]) for x in range(n)]
        def key(xy,mask):
            x,y=xy; return y,tuple(states[x][i] for i in range(3) if mask>>i&1)
        def cond(f,mask):
            mass={}; total={}
            for xy in pairs0:
                k=key(xy,mask); mass[k]=mass.get(k,0)+p[xy]; total[k]=total.get(k,0)+p[xy]*f[xy]
            return {xy:total[key(xy,mask)]/mass[key(xy,mask)] for xy in pairs0}
        def sub(f,g): return {xy:f[xy]-g[xy] for xy in pairs0}
        def A(f,mask): return central(sub(lift(f),cond(lift(f),mask)))
        for _ in range(24):
            f=[Q(rng.randint(-5,5)) for x in states]
            xf=lift(f); base=dot(f,A(f,0))
            assert base==sum((1-l*l)*dot(f,c)**2 for c,l in zip(chars,eigen));count+=1
            for mask in range(8):
                q=cond(xf,mask); r=sub(xf,q); af=A(f,mask)
                cost=dot(f,af)
                assert cost==pathdot(r,r) and 0<=cost<=base;count+=1
                assert pathdot(r,q)==0;count+=1
                for threshold in (Q(0),Q(1,3),Q(1,2),Q(3,4),Q(99,100),Q(1)):
                    soft=sum(dot(af,c)**2 for c,l in zip(chars,eigen) if l>=threshold)
                    assert soft<=(1-threshold**2)*cost;count+=1
                for sup in range(8):
                    if sup&mask!=mask:continue
                    a,b=cond(xf,sup),q; inc=sub(a,b)
                    assert cond(a,mask)==b and pathdot(inc,b)==0;count+=1
                    assert pathdot(sub(xf,b),sub(xf,b))==pathdot(sub(xf,a),sub(xf,a))+pathdot(inc,inc);count+=1
            # exact replica charge norm: E |sum zeta^-r f_r|² = 3 Var f.
            s=Q(0)
            for x,y,z in product(range(n),repeat=3):
                u=add(add(scale(f[x],Z[0]),scale(f[y],Z[2])),scale(f[z],Z[1]))
                s+=norm(u)/n**3
            assert s==3*(dot(f,f)-sum(f)**2/n**2);count+=1
        # Conditional independent interior bit marks given future and retained bit.
        for mask in range(8):
            x0=lift(chars[4]); x1=lift(chars[2]); cross={xy:x0[xy]*x1[xy] for xy in pairs0}
            c0,c1,cc=cond(x0,mask),cond(x1,mask),cond(cross,mask)
            assert all(cc[xy]==c0[xy]*c1[xy] for xy in pairs0);count+=1
        # Exact commuting conditional expectation on three independent replicas:
        # linearity and independent factorization reduce each conditional mean
        # to its own wall. Test explicit enumerated grouped triples on 2-bit source.
    # Direct small rational replica wall enumeration, weights nonuniform.
    X=range(4); mass=[Q(1,10),Q(2,10),Q(3,10),Q(4,10)]; mark=[Q(3),Q(-1),Q(2),Q(7)]
    for q in (1,2):
        buckets={}; totals={}
        means=[sum(mass[x]*mark[x] for x in X if x//2==k)/sum(mass[x] for x in X if x//2==k) for k in range(2)]
        for triple in product(X,repeat=3):
            key=tuple(x//2 for x in triple); w=prodq(mass[x] for x in triple)
            v=(0,0)
            for r,x in enumerate(triple):v=add(v,scale(mark[x],Z[-q*r%3]))
            buckets[key]=buckets.get(key,0)+w; totals[key]=add(totals.get(key,(0,0)),scale(w,v))
        for key,m in buckets.items():
            rhs=(0,0)
            for r,k in enumerate(key):rhs=add(rhs,scale(means[k],Z[-q*r%3]))
            assert scale(1/m,totals[key])==rhs;count+=1
    # Periodic base walls and translation-average coverage (one axis at a time).
    for side in range(12,73):
        for L in range(12,min(side,30)+1):
            wall=set(range(0,side,L)); K=len(wall)
            assert Q(K,side)<=Q(1,L)+Q(1,side);count+=1
            for x in (0,1,side-1):
                assert sum((x-s)%side in wall for s in range(side))==K;count+=1
    # A common slow component is invisible to contrasts, retained by DC.
    # X_i = common + independent fast, Var common=R^-2, Var fast=1.
    for R,N in product(range(2,20),range(1,101)):
        dc=1+Q(N,R*R); detail=Q(1); off=Q(1,R*R)
        assert dc-detail==N*off;count+=1
    print('PASS',count,'exact rational/integer assertions')


def prodq(xs):
    out=Q(1)
    for x in xs:out*=x
    return out

if __name__=='__main__':run()
