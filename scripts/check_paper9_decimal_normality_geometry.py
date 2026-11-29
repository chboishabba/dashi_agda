#!/usr/bin/env python3
"""Exact finite decimal orbit/refinement controls, NOT a normality proof."""
from collections import Counter
from fractions import Fraction
from itertools import product

def counts(s, m, n, offset=0):
    assert m >= 0 and n >= 0 and len(s) >= offset+n+m-1
    return Counter(s[i:i+m] for i in range(offset, offset+n))

def check(s, m, n):
    c, child = counts(s,m,n), counts(s,m+1,n)
    shifted = counts(s,m,n,1)
    p = 10**m
    for w in set(c) | set(shifted) | {v[:-1] for v in child} | {v[1:] for v in child}:
        assert sum(child[w+d] for d in "0123456789") == c[w]
        assert sum(child[d+w] for d in "0123456789") == shifted[w]
        assert c[w]-shifted[w] == int(s[:m]==w)-int(s[n:n+m]==w)
        for d in "0123456789":
            # D_child = D_parent + B * (10 C_child - C_parent)
            assert 10*p*child[w+d]-n == p*c[w]-n+p*(10*child[w+d]-c[w])
    assert sum(c.values()) == n
    assert sum(child.values()) == n

def atan_bounds(q, terms):
    s = sum((Fraction((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(terms)), Fraction())
    t = s+Fraction((-1)**terms,(2*terms+1)*q**(2*terms+1))
    return min(s,t),max(s,t)

def machin_prefix(d):
    a,b=atan_bounds(5,d+8)
    c,e=atan_bounds(239,d+8)
    lo,hi=16*a-4*e,16*b-4*c
    x=lo*10**d
    k=x.numerator//x.denominator
    assert k <= x and hi*10**d < k+1
    return str(k)[1:].zfill(d)

def debruijn10(m):
    # Euler walk on the decimal de Bruijn graph; each m-word once.
    a=[0]*(10*m+1)
    out=[]
    def db(t,p):
        if t>m:
            if m%p==0:
                out.extend(a[1:p+1])
        else:
            a[t]=a[t-p]
            db(t+1,p)
            for j in range(a[t-p]+1,10):
                a[t]=j
                db(t+1,t)
    db(1,1)
    return "".join(map(str,out))

def main():
    cases=0
    for length in range(2,9):
        for bits in product("01",repeat=length):
            s="".join(bits)
            for m in range(1,min(4,length)):
                for n in range(1,length-m+1):
                    check(s,m,n)
                    cases+=1
    pi=machin_prefix(120)
    for m in range(1,7):
        for n in (1,7,19,61,114):
            check(pi,m,n)
            cases+=1
    for m in (1,2,3):
        cyc=debruijn10(m)
        n=len(cyc)
        s=cyc*3
        assert counts(s,m,n)==Counter({"".join(w):1 for w in product("0123456789",repeat=m)})
        assert len(counts(s,m+1,n))==10**m < 10**(m+1)
        check(s,m,n)
        cases+=1
    print({"finite_cases":cases,"pi_fractional_digits":120,"periodic_controls":3,"normality_proved":False})

if __name__=="__main__":
    main()
