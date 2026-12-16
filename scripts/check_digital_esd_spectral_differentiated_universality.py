#!/usr/bin/env python3
"""Finite reference controls, not Agda execution or new empirical evidence."""
from itertools import product
from fractions import Fraction

# Three material coordinates; two additional existing synthetic consumers.
# The third choice of uptake differs in identity even when query is false.
worlds = list(product(range(2), range(2), range(2), range(3), range(2)))
def headline(w):
    return (True, 'same instruction', 'successful launch', (1,1,1), 1, 'same agenda')
def consumers(w):
    a,p,d,v,r = w
    return (a,p,d,int(v == 1),r)
def sig(w):
    a,p,d,*_ = w
    return (a+p+d,a-d,p-d)
assert len(worlds) == 48
assert len({headline(w) for w in worlds}) == 1
assert len({consumers(w) for w in worlds}) == 32
for i in range(5):
    assert any(headline(x)==headline(y) and consumers(x)[i]!=consumers(y)[i]
               for x,y in product(worlds, repeat=2))
assert len({sig(w) for w in worlds}) == 8
for x,y in product(worlds,repeat=2):
    if sig(x)==sig(y): assert x[:3]==y[:3]
    n,a,b=sig(x)
    assert (Fraction(n+2*a-b,3),Fraction(n-a+2*b,3),Fraction(n-a-b,3))==x[:3]

# Original Getenet et al. (2026) Table 2, as retained by PR1595.
# 584 responses; 45 double codes. Synthetic completions only.
def observed(k):
    a,b,c,d,e,f,g = 56+k,126-k,146-k,55+k,115,26,15
    ad,bc=45-k,k
    assert min(a,b,c,d,e,f,g,ad,bc)>=0
    return (a+ad,b+bc,c+bc,d+ad,e,f,g,a+b+c+d+e+f+g+ad+bc,ad+bc)

def mixed(n,b,c,k):
    x,y,z=n-b-c+k,b+c-2*k,k
    assert min(x,y,z)>=0
    return x+y+z,x-z,y-z

reports=set(); spectra=set()
for k in range(46):
    reports.add(observed(k))
    n,a,b=mixed(584,126,146,k)
    assert (n,a,b)==(584,312,272-3*k)
    assert Fraction(272-b,3)==k
    spectra.add((n,a,b))
assert reports=={(101,126,146,100,115,26,15,584,45)}
assert len(spectra)==46

# Exhaustive small nonnegative 2x2 tables, exact inverse of mixed readout.
checks=0
for x00,x10,x01,x11 in product(range(6),repeat=4):
    n=x00+x10+x01+x11
    b=x10+x11; c=x01+x11; k=x11
    dc,u,v=mixed(n,b,c,k)
    assert dc==n and u==n-b-c and b+c-v==3*k
    checks+=1
print(f'PASS: {len(worlds)} synthetic worlds, {len(worlds)**2} ordered world pairs, 8 material signatures, 46 published-table completions, {checks} exact small contingency tables')
