#!/usr/bin/env python3
"""Exact finite convolution/marked-cumulance controls; no Wilson ensemble simulation."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

# Q8, represented as signed basis quaternions; normalized Haar mass 1/8.
G=tuple(product((1,-1),range(4)))
I=(1,0)
def mul(a,b):
    s,i=a;t,j=b
    if i==0:return s*t,j
    if j==0:return s*t,i
    if i==j:return -s*t,0
    return s*t*(1 if (i,j) in ((1,2),(2,3),(3,1)) else -1),6-i-j

def conv(p,q):
    out={g:F(0) for g in G}
    for a,b in product(G,repeat=2):out[mul(a,b)]+=p[a]*q[b]
    return out

def point(g):return {h:F(h==g) for h in G}
def dev(p):return max(abs(8*p[g]-1) for g in G)

def main():
    rng=Random(369);n=0
    # Noncommuting fixed marked links interleaved with independent segments.
    for B in range(1,17):
        for M in range(min(B,5)+1):
            for trial in range(5):
                holes=set(rng.sample(range(B),M));run=0;blocks=0
                for i in range(B+1):
                    if i==B or i in holes:blocks+=run//3;run=0
                    else:run+=1
                assert blocks>=max(0,(B-M)//3-M);n+=1
                p=point(I)
                # Use each consecutive unmarked block as a probability law
                # of density deviation <=1/2, leftovers arbitrary point laws.
                i=0
                while i<B:
                    if i+2<B and not holes.intersection(range(i,i+3)):
                        q={g:F(1,8) for g in G};a,b=rng.sample(G,2);q[a]+=F(1,16);q[b]-=F(1,16)
                        p=conv(p,q);i+=3
                    else:p=conv(p,point(rng.choice(G)));i+=1
                assert sum(p.values())==1;n+=1
                assert dev(p)<=max(F(1,2)**blocks,F(7) if blocks==0 else F(0));n+=1
    # Exact density ratio with finite marked monomial expansion. Each term
    # may have a different support/conditioning; only H is common.
    for _ in range(180):
        weights=[F(rng.randrange(1,8)) for i in range(4)];s=sum(weights);weights=[w/s for w in weights]
        delta=F(1,8);conditional=[]
        for i in range(4):
            v=[F(rng.randrange(-8,9),64) for _ in range(3)];v.append(-sum(v));v=[x/3 for x in v]
            conditional.append([1+x for x in v]);assert max(map(abs,v))<=delta;n+=1
        p=[sum(w*row[j] for w,row in zip(weights,conditional)) for j in range(4)]
        coeff=[F(rng.randrange(-9,10),7) for _ in range(4)]
        marks=[[F(rng.randrange(-5,6),3) for _ in range(4)] for i in coeff]
        mean=sum(c*sum(w*x for w,x in zip(weights,mark)) for c,mark in zip(coeff,marks))
        cap=sum(abs(c)*sum(w*abs(x) for w,x in zip(weights,mark)) for c,mark in zip(coeff,marks))
        for j in range(4):
            got=sum(c*sum(w*x*row[j] for w,x,row in zip(weights,mark,conditional))/p[j] for c,mark in zip(coeff,marks))
            assert abs(got-mean)<=2*delta/(1-delta)*cap;n+=1
    # Literal additive cochain support: separated labelled tuples retain a
    # buffer after blocking. All offsets including overlapping face rows.
    for m in (2,3,4):
        for B in (3,5,7):
            L=m*B
            for _ in range(400):
                x,y=rng.randrange(B),rng.randrange(B);u,v=rng.randrange(2*m-1),rng.randrange(2*m-1)
                coarse=m*min((x-y)%B,(y-x)%B);fine=min((m*x+u-m*y-v)%L,(m*y+v-m*x-u)%L)
                assert fine>=coarse-2*(m-1);n+=1
    print(n,'exact finite controls PASS')
if __name__=='__main__':main()
