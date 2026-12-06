#!/usr/bin/env python3
"""Independent direct convolution vs literal radix-2 chart; finite model only."""
from random import Random
from math import isqrt

PRIMES = (998244353, 1004535809)

def transform(a, p, inverse=False):
    n = len(a)
    bits = n.bit_length()-1
    a = list(a)
    for i in range(n):
        j = int(f"{i:0{bits}b}"[::-1], 2)
        if i < j:
            a[i],a[j] = a[j],a[i]
    h = 1
    while h < n:
        w = pow(3,(p-1)//(2*h),p)
        if inverse:
            w = pow(w,p-2,p)
        seen = set()
        for i in range(n//2):
            j = i % h
            k = (i//h)*(2*h)+j
            assert k not in seen and k+h not in seen
            seen.update((k,k+h))
            x,y = a[k],a[k+h]*pow(w,j,p)%p
            a[k],a[k+h] = (x+y)%p,(x-y)%p
        assert seen == set(range(n))
        h *= 2
    return [x*pow(n,p-2,p)%p for x in a] if inverse else a

def main():
    rng = Random(369)
    roots=products=coefficients=0
    for p in PRIMES:
        assert all(p%q for q in range(2,isqrt(p)+1))
        for b in range(1,22):
            n=1<<b
            w=pow(3,(p-1)//n,p)
            assert pow(w,n,p)==1 and pow(w,n//2,p)==p-1
            assert n*pow(n,p-2,p)%p==1
            roots+=1
        for bits in range(1,10):
            n=1<<bits
            for _ in range(8):
                a=[rng.randrange(65536) for _ in range(rng.randrange(1,n//2+1))]
                b=[rng.randrange(65536) for _ in range(rng.randrange(1,n//2+1))]
                aa=a+[0]*(n-len(a));bb=b+[0]*(n-len(b))
                fa=transform(aa,p);fb=transform(bb,p)
                assert transform(fa,p,True)==aa
                c=transform([x*y%p for x,y in zip(fa,fb)],p,True)
                expected=[0]*n
                for i,x in enumerate(a):
                    for j,y in enumerate(b):
                        expected[i+j]=(expected[i+j]+x*y)%p
                assert c==expected
                products+=1;coefficients+=n
    print(f"SPECTRAL_MODEL_PASS roots={roots} products={products} coefficients={coefficients}",flush=True)

if __name__=="__main__":
    main()
