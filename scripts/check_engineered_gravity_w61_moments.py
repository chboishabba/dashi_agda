#!/usr/bin/env python3
"""Exact rational Taylor coefficients and remainders for cutoff matter moments."""
from fractions import Fraction as Q

def binom(a,n):
    c=Q(1)
    for k in range(n): c*= (a-k)/(k+1)
    return c

def coefficients(j,a,K=16):
    # Taylor coefficient of [sqrt(1+t)*I_j(a;t)-I_j(a+1/2;t)]/t,
    # I_j(a;t)=int_0^1 x^j (1+t*x*x)^a dx.
    return [sum(binom(Q(1,2),k-i)*binom(a,i)/Q(j+2*i+1) for i in range(k+1))
            -binom(a+Q(1,2),k)/Q(j+2*k+1) for k in range(1,K+1)]

def remainder(j,K,T):
    # |unshifted coefficient c_k| <= (k+2)/(j+1).
    return T**K*((K+3)/(1-T)+T/(1-T)**2)/(j+1)

def derivative_remainder(j,K,T):
    # sum_{l>=K} l(l+3) T^(l-1)/(j+1).
    return T**(K-1)*(Q(K*(K+3))/(1-T)+(2*K+3)*T/(1-T)**2+T*(1+T)/(1-T)**3)/(j+1)

if __name__=='__main__':
    T=Q(1,10); K=16
    for j,a in [(2,Q(1,2)),(4,Q(-1,2)),(2,Q(-1,2)),(2,Q(0))]:
        c=coefficients(j,a,K); assert c[0]==Q(1,(j+1)*(j+3))
        err=remainder(j,K,T); derr=derivative_remainder(j,K,T)
        lower=c[0]-sum(abs(v)*T**i for i,v in enumerate(c[1:],1))-err
        assert lower>0 and err<Q('1e-14') and derr<Q('1e-12')
        print(j,a,'lower',float(lower),'remainder',float(err),'derivative remainder',float(derr))
    print('PASS: exact moment-series coefficient and uniform remainder bounds on 0<=t<=.1')
