#!/usr/bin/env python3
"""Exact coordinate and marked transport regression; finite Q8 comparator."""
from collections import defaultdict
from itertools import product
from math import prod


def mul(a, b):
    # Q8: signed basis 1,i,j,k. This table is noncommutative.
    table = ((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
    return (1 if a*b > 0 else -1)*table[abs(a)-1][abs(b)-1]


def inv(x):
    return x if abs(x)==1 else -x


def hol(xs):
    ans=1
    for x in xs:
        ans=mul(ans,x)
    return ans


def reopen(w, tail):
    return (mul(w,inv(hol(tail))),)+tuple(tail)


def sort_pairs(xs, count):
    xs=list(xs)
    swaps=[]
    for i in range(1,count):
        for j in range(2*i-1,i-1,-1):
            xs[j],xs[j+1]=xs[j+1],xs[j]
            swaps.append(j)
    return xs,swaps


def main():
    checks=0
    for count,spectators in ((0,5),(1,3),(2,7),(3,0),(8,19),(64,896)):
        labels=list(range(2*count+spectators))
        sorted_,swaps=sort_pairs(labels,count)
        expected=list(range(0,2*count,2))+list(range(1,2*count,2))+labels[2*count:]
        assert sorted_==expected
        checks+=len(labels)
        assert len(swaps)==count*(count-1)//2
        checks+=1
        for j in reversed(swaps):
            sorted_[j],sorted_[j+1]=sorted_[j+1],sorted_[j]
        assert sorted_==labels
        checks+=len(labels)
    group=(-4,-3,-2,-1,1,2,3,4)
    for length in (1,2,3,4):
        for xs in product(group,repeat=length):
            w=hol(xs)
            assert reopen(w,xs[1:])==xs
            assert hol(reopen(w,xs[1:]))==w
            checks+=2
    def marks(x):
        u,v,a,b,s=x
        # A positive coupled weight; deliberately not a product measure.
        p=hol((u,a,inv(v),s,inv(b)))
        q=hol((v,b,inv(u),inv(s),a))
        weight=(3+(p==1)-(p==-1))*(3+(q==1)-(q==-1))
        F=int(hol((u,s,a))==1)-int(hol((u,s,a))==-1)
        G=int(hol((b,v,inv(s)))==1)-int(hol((b,v,inv(s)))==-1)
        return (weight,weight*F,weight*G,weight*F*G)
    original=defaultdict(lambda:[0]*4)
    reopened=defaultdict(lambda:[0]*4)
    for u,v,a,b,s in product(group,repeat=5):
        x=(u,v,a,b,s)
        key=(mul(u,v),mul(a,b))
        for k,z in enumerate(marks(x)):
            original[key][k]+=z
    for w,z,v,b,s in product(group,repeat=5):
        x=(mul(w,inv(v)),v,mul(z,inv(b)),b,s)
        assert (mul(x[0],x[1]),mul(x[2],x[3]))==(w,z)
        checks+=1
        for k,m in enumerate(marks(x)):
            reopened[(w,z)][k]+=m
    for key in original:
        assert original[key]==reopened[key]
        checks+=4
        assert original[key][0]>0
        checks+=1
    print('coarse blocks',len(original),'marked columns',4,'spectators',1)
    print('PASS',checks,'counted exact checks')


if __name__=='__main__':
    main()
