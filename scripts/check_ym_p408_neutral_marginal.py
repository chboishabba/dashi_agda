"""Exact neutral two-curvature transport on the native translated additive face map.
No Wilson running-coupling or mass-gap inference. Fractions throughout.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict
from functools import lru_cache

@lru_cache(None)
def law(a,L):
    if a==0:return tuple((x,F(1,L)) for x in range(L))
    return tuple((x,F(min(x+1,2*L-1-x),L*L)) for x in range(2*L-1))

@lru_cache(None)
def shift(a,b,L,s):
    """Normalized 1D displacement kernel; y=x+s, output root r."""
    out=defaultdict(F)
    for x,px in law(a,L):
        for y,py in law(b,L):
            if (x+s-y)%L==0:out[(x+s-y)//L]+=L*px*py
    return {r:v for r,v in out.items() if v}

def contact(a,b,L):
    if not a and not b:return {0:F(1)}
    if a!=b:return {0:F(L+1,2*L),a-b:F(L-1,2*L)}
    return {-1:F(L*L-1,6*L*L),0:F(2*L*L+1,3*L*L),1:F(L*L-1,6*L*L)}

def fixed(a,b):
    if not a and not b:return {0:F(1)}
    if a!=b:return {0:F(1,2),a-b:F(1,2)}
    return {-1:F(1,6),0:F(2,3),1:F(1,6)}

def mix(a,b,L,u):
    v=defaultdict(F)
    for s,x in u.items():
        for r,k in shift(a,b,L,s).items():v[r]+=x*k
    return {r:x for r,x in v.items() if x}

def dist(a,b):return sum(abs(a.get(x,0)-b.get(x,0)) for x in a.keys()|b.keys())

def weighted_dist(a,b):
    return sum((1+sum(map(abs,k)))*abs(a.get(k,0)-b.get(k,0)) for k in a.keys()|b.keys())

def average(a,b):
    return {k:(a.get(k,0)+b.get(k,0))/2 for k in a.keys()|b.keys()}

def tensor(xs):
    return {tuple(k for k,_ in z):prod(v for _,v in z) for z in product(*(x.items() for x in xs))}

def prod(xs):
    out=F(1)
    for x in xs:out*=x
    return out

def main():
    n=0
    for a,b in product(range(2),repeat=2):
        for L in (2,3,4,5,8,16):
            for s in range(-2*L,2*L+1):
                v=shift(a,b,L,s);assert sum(v.values())==1;n+=1
                assert dist(v,shift(a,b,L,0))<=2*min(F(1),F(abs(s),L));n+=1
                if b:
                    assert dist(average(v,shift(a,b,L,-s)),shift(a,b,L,0))<=2*F(s*s,L*L);n+=1
            assert shift(a,b,L,0)==contact(a,b,L);n+=1
            assert mix(a,b,L,fixed(a,b))==fixed(a,b);n+=1
            for m in (2,3,4):
                for s in (-9,-2,0,1,7):
                    assert mix(a,b,m,shift(a,b,L,s))==shift(a,b,L*m,s);n+=1
    faces=list(combinations(range(4),2))
    for I,J in product(faces,repeat=2):
        for L in (2,3,8,16):
            P=tensor([fixed(int(k in I),int(k in J)) for k in range(4)])
            C=tensor([contact(int(k in I),int(k in J),L) for k in range(4)])
            assert sum(P.values())==sum(C.values())==1;n+=1
            assert dist(C,P)<=F(len(set(I)^set(J)),L)+F(2*len(set(I)&set(J)),3*L*L);n+=1
            for s in ((1,0,-1,2),(0,0,0,0),(-3,2,0,1)):
                D=tensor([shift(int(k in I),int(k in J),L,s[k]) for k in range(4)])
                assert dist(D,C)<=2*min(F(1),F(sum(map(abs,s)),L));n+=1
                assert weighted_dist(D,C)<=20*F(sum(map(abs,s)),L);n+=1
                Dminus=tensor([shift(int(k in I),int(k in J),L,-s[k]) for k in range(4)])
                tang=sum(abs(s[k]) for k in J);normal=sum(abs(s[k]) for k in range(4) if k not in J)
                assert dist(average(D,Dminus),C)<=2*F(normal,L)+2*F(tang*tang,L*L);n+=1
    # Actual periodic 4D translated face map: normalized totals and exact same-law marginal.
    for L in (2,3):
        side=2*L;roots=list(product(range(2),repeat=4));fine=list(product(range(side),repeat=4));N=len(roots)
        fields=[{x:F(((sum((i+1)*v for i,v in enumerate(x))+seed*7)**2)%17-8,5) for x in fine} for seed in range(4)]
        weights=(F(1,10),F(2,10),F(3,10),F(4,10))
        cov=lambda a,b:sum(w*x*y for w,x,y in zip(weights,a,b))-sum(w*x for w,x in zip(weights,a))*sum(w*y for w,y in zip(weights,b))
        coarse=[]
        for I in faces:
            totals=[]
            for f in fields:
                t=F(0)
                for b in roots:
                    for u in product(range(L),repeat=4):
                        for v in product(range(L),repeat=2):
                            x=tuple((L*b[k]+u[k]+(v[I.index(k)] if k in I else 0))%side for k in range(4))
                            t+=f[x]/L**4
                assert t*L**2==sum(f.values());n+=1;totals.append(t)
            coarse.append(totals)
        for a,b in product(coarse,repeat=2):
            fine_totals=[sum(f.values()) for f in fields]
            assert cov(a,b)/N==cov(fine_totals,fine_totals)/len(fine);n+=1
            r=F(3,2);err=[F((j-2)**2,7) for j in range(4)];new=[r*x+y for x,y in zip(a,err)]
            assert cov(new,new)==r*r*cov(a,a)+2*r*cov(a,err)+cov(err,err);n+=1
    print('PASS exact rational checks:',n)
    for I,J in (((0,1),(0,1)),((0,1),(0,2)),((0,1),(2,3))):
        P=tensor([fixed(int(k in I),int(k in J)) for k in range(4)])
        print('face pair',I,J,'central weight',P[(0,0,0,0)],'support',len(P),'total',sum(P.values()))
if __name__=='__main__':main()
