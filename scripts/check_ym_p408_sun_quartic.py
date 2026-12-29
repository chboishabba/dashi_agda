#!/usr/bin/env python3
"""Exact SU(N) local Haar/Laplace coefficients; not a Wilson mass-gap test.
Johl Brown/DASHI, ChatGPT-assisted. Classical matrix trace, Wick and Haar
Jacobian identities; Wilson/Balaban normalized trace convention.
"""
import sympy as s
from itertools import product
from random import Random
count=0
def ck(a,b):
    global count
    assert s.expand(a-b)==0,(a,b)
    count+=1
def basis(n):
    out=[]
    for i in range(n):
        for j in range(i+1,n):
            x=s.zeros(n); x[i,j]=x[j,i]=1; out.append((x,2))
            x=s.zeros(n); x[i,j]=-s.I; x[j,i]=s.I; out.append((x,2))
    for k in range(1,n):
        out.append((s.diag(*([1]*k+[-k]+[0]*(n-k-1))),k*(k+1)))
    return out
def tr(a): return s.expand(s.trace(a))
def norm2(a): return tr(a.H*a)
def e1(x,aa,n):
    return -sum(tr((x-a)**4)-tr((x*a-a*x)**2) for a in aa)/(24*n)
rng=Random(408)
for n in range(2,5):
    d=n*n-1; m=6; sig=s.Rational(n,m); bs=basis(n); I=s.eye(n)
    for i,j in product(range(n),repeat=2):
        M=s.zeros(n); M[i,j]=1
        A=sum((T*M*T/g for T,g in bs),s.zeros(n))
        for a,b in product(range(n),repeat=2): ck(A[a,b],(tr(M)*I-M/n)[a,b])
    w4=sum(sig**2*(2*tr(T*T*V*V)+tr(T*V*T*V))/(g*h) for T,g in bs for V,h in bs)
    ck(w4,sig**2*s.Rational(2*d*d-d,n))
    ep4=-s.Rational(m,24*n)*w4
    ck(-ep4-s.Rational(n,12)*sig*d,-s.Rational(d,8*m))
    aa=[sum((s.I*rng.randint(-2,2)*T for T,g in bs),s.zeros(n)) for i in range(m)]
    mean=sum(aa,s.zeros(n))/m; DD=[a-mean for a in aa]
    C=sum((a*a for a in DD),s.zeros(n))/m; Y0=sum(norm2(a) for a in DD)/(2*n)
    x=aa[1]+aa[2]
    for a in aa:
        raw=sum(tr((-x)**i*a**(4-i))/(s.factorial(i)*s.factorial(4-i)) for i in range(5))
        ck(raw,(tr((x-a)**4)-tr((x*a-a*x)**2))/24)
    Y1=-sum((tr((a-b)**4)-tr((a*b-b*a)**2))/24 for i,a in enumerate(aa) for b in aa[i+1:])/(m*n)
    delta=s.Rational(m,8*n)*norm2(C)
    ck(e1(mean,aa,n)-Y1,delta)
    # Gaussian quadratic coefficient using rational Wick contraction.
    ep2=-sig/(24*n)*sum(s.Rational(4*d-2,n)*norm2(D)+2*n*norm2(a) for D,a in zip(DD,aa))
    # Verify the commutator/quadratic expectation directly with basis traces.
    direct=0
    for T,g in bs:
        X=s.I*T
        for a,D in zip(aa,DD):
            direct-=sig/g*(4*tr(X*X*D*D)+2*tr(X*D*X*D)-tr((X*a-a*X)**2))/(24*n)
    ck(ep2,direct)
    jmean=-s.Rational(n,12)*(norm2(mean)+sig*d)
    ck(-delta-ep2-ep4+jmean,-delta+s.Rational(d,2*m)*Y0-s.Rational(d,8*m))
    ck(delta-ep4-s.Rational(n,12)*sig*d,delta-s.Rational(d,8*m))
print(f'PASS {count} exact assertions (SU(2)..SU(4), Gaussian Wick and quartic coefficients)')
