#!/usr/bin/env python3
"""Finite synthetic oracle, not a WHIR or MPC security test."""
from itertools import product
from collections import Counter

def main():
    shares = 0
    for q in range(2,65):
        for x in range(q):
            c = Counter((x-r)%q for r in range(q))
            assert c == {s:1 for s in range(q)}
            for r in range(q):
                assert (r+(x-r)%q)%q == x
                shares += 1
    print("share reconstruction and uniform second share cases", shares)
    q=17
    checks=0
    for n in range(1,5):
        for seed in range(32):
            v=[(i*i+seed*i+7*seed)%q for i in range(2**n)]
            for b in product((0,1),repeat=n):
                w=v[:]
                for x in b:
                    mid=len(w)//2
                    w=[((1-x)*a+x*c)%q for a,c in zip(w[:mid],w[mid:])]
                j=sum(x<<(n-1-i) for i,x in enumerate(b))
                assert w==[v[j]]
                checks+=1
    print("selector checks",checks)
    # Product of MLEs vs MLE of product, t=2 for Boolean vector (0,1).
    assert (2*2-2)%17 != 0
    # A zero unweighted aggregate is not pointwise vanishing.
    assert (1+16)%17==0 and (1,16)!=(0,0)
    print("negative controls pass")

if __name__=="__main__":
    main()
