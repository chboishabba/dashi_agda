"""TG97 exact SU2 replica plaquette and signed parity-current checks."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

I = (F(1), F(0), F(0), F(0))

def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)

def inv(a): return (a[0], *(-x for x in a[1:]))
def prod(xs):
    q=I
    for x in xs: q=mul(q,x)
    return q

def coeff(a,b):
    m=[tuple((x+y)/2 for x,y in zip(u,v)) for u,v in zip(a,b)]
    d=[tuple((x-y)/2 for x,y in zip(u,v)) for u,v in zip(a,b)]
    return {s:2*prod([d[i] if s>>i&1 else m[i] for i in range(4)])[0] for s in range(16) if s.bit_count()%2==0}

def chi(s,x): return (-1)**((s&x).bit_count())

def main():
    rng=Random(9701); n=0
    q=(F(3,5),F(4,5),F(0),F(0)); r=(F(3,5),F(12,25),F(16,25),F(0))
    a=[I]*4; b=[q,r,inv(r),inv(q)]; c=coeff(a,b)
    assert prod(a)==prod(b)==I and mul(q,r)!=mul(r,q); n+=1
    assert c[3]==-F(24,125) and c[5]==F(24,125) and c[6]==F(8,25) and c[15]==F(2,25); n+=1
    assert c[3]*c[5]*c[6]<0; n+=1
    def unit():
        v=[F(rng.randrange(-4,5),5) for _ in range(3)]; d=1+sum(x*x for x in v)
        return ((2-d)/d, *(2*x/d for x in v))
    for _ in range(120):
        a=[unit() for _ in range(4)]; b=[unit() for _ in range(4)]; c=coeff(a,b)
        for x in range(16):
            u=[b[i] if x>>i&1 else a[i] for i in range(4)]; v=[a[i] if x>>i&1 else b[i] for i in range(4)]
            assert prod(u)[0]+prod(v)[0]==sum(z*chi(s,x) for s,z in c.items()); n+=1
    # Two overlapping plaquette inventories; signed hyperedges including quartics.
    edges=[3,5,6,15,12,24,48,60]
    for _ in range(80):
        ts=[F(rng.randrange(-4,5),5) for h in edges]; w={0:F(1)}
        for h,t in zip(edges,ts):
            old=w.copy()
            for s,z in old.items(): w[s^h]=w.get(s^h,F(0))+t*z
        direct=[]
        for x in range(64):
            z=F(1)
            for h,t in zip(edges,ts): z*=1+t*chi(h,x)
            direct.append(z)
        assert w[0]>0 and sum(direct)==64*w[0]; n+=1
        for s in range(64):
            assert sum(z*chi(s,x) for x,z in enumerate(direct))==64*w.get(s,0); n+=1
        f,g,k=rng.choice([1,2,4,7,16,32]),rng.choice([1,2,8,13,16,32]),rng.choice(edges)
        def moment(s): return w.get(s,F(0))/w[0]
        def ev(s): return sum(z*chi(s,x) for x,z in enumerate(direct))/sum(direct)
        assert moment(f)==moment(g)==0; n+=1
        assert moment(f^g^k)-moment(f^g)*moment(k)==ev(f^g^k)-ev(f^g)*ev(k); n+=1
    print(f'{n} exact rational controls PASS')

if __name__=='__main__': main()
