"""TG101: constructive reveal of both endpoint tori and exact finite martingale."""
from itertools import product
from math import prod
from fractions import Fraction as Q
from random import Random

def schedule(dims):
    # Parent lowers the last nonzero coordinate. All nonwrap chords can be
    # moved down along the highest nonzero coordinate after their own axis.
    sites=list(product(*(range(n) for n in dims)))
    known=set()
    def shift(x,i,step):
        z=list(x)
        z[i]=(x[i]+step)%dims[i]
        return tuple(z)
    for x in sites:
        if any(x):
            j=max(i for i in range(3) if x[i])
            known.add((shift(x,j,-1),j))
    assert len(known)==prod(dims)-1
    for i in range(3):
        known.add((shift((0,0,0),i,-1),i))
    used=set()
    def add(x,i,j):
        y=shift(x,j,-1)
        rest={(y,i),(y,j),(shift(y,i,1),j)}
        assert (x,i) not in known and rest<=known
        face=frozenset(rest|{(x,i)})
        assert len(face)==4 and face not in used
        used.add(face)
        known.add((x,i))
    for i in [2,1,0]:
        for x in sorted(sites,key=sum):
            if x[i]<dims[i]-1 and (x,i) not in known:
                add(x,i,max(j for j in range(3) if x[j]))
    for i in range(3):
        for x in sorted(sites,key=sum):
            if x[i]==dims[i]-1 and (x,i) not in known:
                add(x,i,max(j for j in range(3) if j!=i and x[j]))
    assert len(known)==3*prod(dims)
    return len(used)

def main():
    count=0
    for dims in product([4,6,8,10],repeat=3):
        count+=schedule(dims)
    print(count,'face completions PASS',flush=True)
    rng=Random(10119)
    for _ in range(40):
        rows=[(bits,rng.randrange(1,30),rng.randrange(-10,10),rng.randrange(-10,10))
              for bits in product([0,1],repeat=5)]
        delta=Q(rng.randrange(1,10),11)
        def mass(n):
            tab={}
            for x,w,u,v in rows:
                key=x[:n]
                a,b,c=tab.get(key,(0,0,0))
                tab[key]=(a+w,b+w*u,c+w*v)
            return tab
        tot=Q(0)
        def norm(tab):
            return sum((b*b-delta*c*c)/a for a,b,c in tab.values())
        for n in range(5):
            before,after=mass(n),mass(n+1)
            val=Q(0)
            for key,(a,b,c) in before.items():
                l,p,q=after[key+(0,)]
                r,s,t=after[key+(1,)]
                val+=Q(l*r,a)*((Q(p,l)-Q(s,r))**2-delta*(Q(q,l)-Q(t,r))**2)
            assert val==norm(after)-norm(before)
            tot+=val
            count+=1
        assert tot==norm(mass(5))-norm(mass(0))
        count+=1
    print(count,'total controls PASS')
if __name__=='__main__':
    main()
