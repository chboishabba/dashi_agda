"""Exact staggered frozen-exterior Wilson cycle and its quartic soft mode."""
from fractions import Fraction as F
from itertools import product
from random import Random

I=(F(1),F(0),F(0),F(0))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(c,a): return tuple(c*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def unit(v):
    h=dot(v,v)
    return ((1-h)/(1+h),)+tuple(2*x/(1+h) for x in v)

def layout(w,h):
    xy=[(x,0) for x in range(w)]+[(w,y) for y in range(h)]+[(x,h) for x in range(w,0,-1)]+[(0,y) for y in range(h,0,-1)]
    pts=[(2,2,x+2,y+2) for x,y in xy]
    L=max(w,h)+6
    def shift(v,j,s): return tuple((x+(s if i==j else 0))%L for i,x in enumerate(v))
    idx={v:i for i,v in enumerate(pts)}
    eps={v:(-1)**i for i,v in enumerate(pts)}
    exterior={}; edges=set(); rows=set()
    for v in pts:
        for j in (0,2,3):
            for s in (-1,1):
                u=shift(v,j,s)
                row=(j,v if s==1 else u)
                rows.add(row)
                if u in idx:
                    assert eps[u]==-eps[v]
                    edges.add(tuple(sorted((idx[u],idx[v]))))
                else:
                    assert exterior.setdefault(u,eps[v])==eps[v]
    n=len(pts)
    assert edges=={tuple(sorted((i,(i+1)%n))) for i in range(n)}
    assert len(rows)==5*n
    return pts,eps,exterior,rows,shift

def main():
    rng=Random(369); count=0
    for w,h in [(1,1),(2,2),(2,3),(3,4),(4,5)]:
        pts,eps,ext,rows,shift=layout(w,h); n=len(pts)
        for _ in range(100):
            u=[unit(tuple(F(rng.randint(-7,7),rng.randint(1,8)) for _ in range(3))) for _ in pts]
            q=dict(zip(pts,u)); ground={v:scale(eps[v],I) for v in pts}
            def at(v,values): return values[v] if v in values else scale(ext[v],I)
            # All transverse links are I; the actual incident Wilson rows reduce to these dots.
            def energy(values): return sum(1-dot(at(v,values),at(shift(v,j,1),values)) for j,v in rows)
            delta=[sub(a,ground[v]) for a,v in zip(u,pts)]
            assert energy(ground)==2*n
            assert energy(q)-energy(ground)==sum(dot(sub(delta[i],delta[(i+1)%n]),sub(delta[i],delta[(i+1)%n])) for i in range(n))/2
            count+=2
        # Common imaginary component, exact rational unit circle.
        for k in range(1,100):
            v=F(k,100); t=(1-v*v)/(1+v*v); r=2*v/(1+v*v)
            q={p:(eps[p]*t,r,F(0),F(0)) for p in pts}
            assert energy(q)-2*n==2*n*(1-t)**2
            count+=1
    print(f'{count} exact rational energy assertions PASS; 5 original cycle layouts verified')

if __name__=='__main__': main()
