#!/usr/bin/env python3
"""Independent exact arithmetic diagnostic, NOT native kernel acceptance."""
from math import isqrt
from fractions import Fraction

A,B,C=13591409,545140134,640320**3
BITS=(0,1,2,7,16,32,64,128)

def main():
    prefix=[(1,1,0)]
    for j in range(155):
        p,q=(1,1) if j==0 else (-24*(2*j-1)*(6*j-5)*(6*j-1),C*j**3)
        P,Q,T=prefix[-1]
        prefix.append((P*p,Q*q,T*q+P*p*(A+B*j)))
    def window(n,b,f=1,g=1):
        _,q,t=prefix[n+1]; _,Q,T=prefix[n+2]
        lo,hi=sorted((Fraction(t*f,q*f),Fraction(T*g,Q*g)))
        s=2**b; r=isqrt(10005*s*s)
        assert r*r<=10005*s*s<(r+1)**2
        return Fraction(426880*r,s)/hi,Fraction(426880*(r+1),s)/lo
    checks=0
    for n in range(24):
        for b in BITS:
            k=41*(n+b); j=(k+4)//41
            assert j==n+b and k+2>=b
            l,u=window(n,b); L,U=window(j,k+2)
            assert l<=L<=U<=u
            assert window(n,b,7,13)==(l,u)
            checks+=1
    print('PASS',checks,'cofinal windows and',checks,'independent renormalizations')
if __name__=='__main__': main()
