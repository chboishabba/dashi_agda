#!/usr/bin/env python3
"""Exact binary cut and literal block-seam filling incidence controls."""
from fractions import Fraction as F
from itertools import product
from random import Random

def chi(r,x): return (-1)**((r&x).bit_count()%2)

def cut_check(n, rows, ratios, cuts, u):
    # exp(J_e chi) up to common scalar: ratio exp(2J_e)>0.
    def w(x, ids):
        v=F(1)
        for i in ids:
            if chi(rows[i],x)==1:v*=ratios[i]
        return v
    hit=[{i for i,r in enumerate(rows) if chi(r,y)==-1} for y in cuts]
    assert all(chi(u,y)==-1 for y in cuts)
    assert all(not a&b for i,a in enumerate(hit) for b in hit[i+1:])
    orbit={0}
    for y in cuts:orbit|={x^y for x in orbit}
    assert len(orbit)==2**len(cuts)
    seen=set();z=c=F(0);count=1
    for x in range(1<<n):
        if x in seen:continue
        pts=[x^a for a in orbit];seen.update(pts)
        mass=sum(w(v,range(len(rows))) for v in pts)
        num=sum(w(v,range(len(rows)))*chi(u,v) for v in pts)
        pred=F(chi(u,x));bound=F(1)
        for ids in hit:
            a=F(1);b=F(1)
            for i in ids:
                a*=ratios[i] if chi(rows[i],x)==1 else 1
                b*=ratios[i] if chi(rows[i],x)==-1 else 1
            pred*=(a-b)/(a+b)
            R=F(1)
            for i in ids:R*=max(ratios[i],1/ratios[i])
            bound*=(R-1)/(R+1)
        assert num==mass*pred;assert abs(pred)<=bound;count+=2
        z+=mass;c+=num
    assert z==sum(w(x,range(len(rows))) for x in range(1<<n));count+=1
    assert c==sum(w(x,range(len(rows)))*chi(u,x) for x in range(1<<n));count+=1
    return count

def seam_controls(b):
    # Two adjacent boxes along axis i, anchors with zero transverse offsets.
    # Integer oriented 1-chain and literal plaquette boundaries.
    def step(x,j,d=1):return tuple(a+(d if k==j else 0) for k,a in enumerate(x))
    def path(x,axes):
        out={}
        for j in axes:
            key=(x,j);out[key]=out.get(key,0)+1;x=step(x,j)
        return x,out
    def add(dst,src,k=1):
        for e,v in src.items():dst[e]=dst.get(e,0)+k*v
        return {e:v for e,v in dst.items() if v}
    count=0
    for i in range(4):
        for t in product(range(b),repeat=3):
            x=list(t);x.insert(i,b-1);x=tuple(x);origin=(0,)*4;right=step(origin,i,b)
            axes=[j for j in range(4) for _ in range(x[j])]
            end,A=path(origin,axes+[i]);assert end==step(x,i)
            _,B=path(origin,[i]*b+[j for j in range(4) if j!=i for _ in range(x[j])])
            # Bubble all i-steps left, charging one elementary face per swap.
            seq=axes+[i];Fsum={};swaps=0
            while True:
                k=next((k for k in range(len(seq)-1) if seq[k]!=i and seq[k+1]==i),None)
                if k is None:break
                z,_=path(origin,seq[:k]);j=seq[k]
                _,p=path(z,[j,i]);_,q=path(z,[i,j]);Fsum=add(Fsum,add(p,q,-1));swaps+=1
                seq[k],seq[k+1]=seq[k+1],seq[k]
            assert Fsum==add(A,B,-1);count+=1
            assert swaps<=3*b*(b-1);count+=1
            # All faces stay in union of the two boxes and their interface.
            assert all(0<=v[i]<=b and all(0<=v[j]<b for j in range(4) if j!=i) for v,j in Fsum);count+=1
    return count

def main():
    rng=Random(369);count=0;cyclic=0
    for m in range(1,5):
        n=m+2;cuts=[1<<i for i in range(m)];u=(1<<m)-1
        for _ in range(32):
            rows=[];ratios=[]
            # Multiple interactions per cut, including dependent rows, plus a shared complement.
            for i in range(m):
                for _ in range(3):rows.append((1<<i)|(rng.randrange(4)<<m))
            rows.extend([1<<m,1<<(m+1),3<<m]);cyclic+=1
            ratios=[rng.choice([F(1,3),F(1,2),F(2),F(3)]) for r in rows]
            count+=cut_check(n,rows,ratios,cuts,u)
    seam=sum(seam_controls(b) for b in (2,3,4))
    print(count,'exact signed cut assertions;',cyclic,'cyclic fixtures;',seam,'literal seam filling assertions PASS')
if __name__=='__main__':main()
