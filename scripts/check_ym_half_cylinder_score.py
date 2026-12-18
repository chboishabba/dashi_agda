#!/usr/bin/env python3
"""Exact finite positive-transfer controls for the normalized half-cylinder tangent."""
from fractions import Fraction as Q
from itertools import product
import sympy as sp

count=0
def check(x):
    global count
    assert x
    count += 1

# M=2m, ratio y=lambda_j/lambda_i; both positive and kernel edge.
for m in range(1,21):
    M=2*m
    for den in range(1,21):
        for num in range(den+1):
            y=Q(num,den)
            L=(1+y)*sum(y**j for j in range(M))/2
            J=(1+y)*sum(y**j for j in range(m))/2
            # Z omitted from both squared tangent and pressure coefficient.
            check(L==J*(1+y**m))
            ratio=4*J*J/(M*L)
            check(0<=ratio<=1)
            if y!=1:
                check(ratio==Q(2,M)*(1+y)/(1-y)*(1-y**m)/(1+y**m))
                check(ratio<=Q(2,M)*(1+y)/(1-y))
            else:
                check(ratio==1)
            if y==0:
                check(ratio==Q(2,M))

# Genuine noncommuting positive transfer and diagonal score. Differentiate
# the polynomial powers via insertion, using exact rational arithmetic.
for a,b,c,u,v,m in product([2,3],[1,2],[1],[0,1],[-1,2],range(1,5)):
    K=sp.Matrix([[a,c],[c,b]])
    if K.det()<=0: continue
    A=sp.diag(u,v)
    M=2*m
    Z=sp.trace(K**M)
    Kdot=(A*K+K*A)/2
    def dp(n):
        return sum((K**j*Kdot*K**(n-j-1) for j in range(n)),sp.zeros(2))
    mean=sp.trace(A*K**M)/Z
    B=A-mean*sp.eye(2)
    S=dp(m)-m*mean*K**m
    W=dp(M)-M*mean*K**M
    pressure=M*sp.trace(B*W)/Z
    half=4*sp.trace(S.T*S)/Z
    check(W==S*K**m+K**m*S)
    check(pressure>=half>=0)
    check(sp.trace(K**m*S)==0)
    # Midpoint full common-normalized signed pairing derivative.
    F=sp.diag(1,-2)
    derivative=2*sp.trace(S*F*K**m*F)/Z
    direct=(sp.trace(F*dp(m)*F*K**m)+sp.trace(F*K**m*F*dp(m)))/Z-M*mean*sp.trace(F*K**m*F*K**m)/Z
    check(derivative==direct)
    check(derivative**2<=half*sp.trace((F*K**m*F).T*(F*K**m*F))/Z)
print(f'PASS {count} exact rational controls')
