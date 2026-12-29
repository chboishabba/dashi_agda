#!/usr/bin/env python3
"""Exact external axial mixed-wave Taylor transport at L=4.
Formal t=i*p: sign-node Laurent coefficients and all Taylor jets are rational.
No numerical alias cutoff, no internal quadrature or infinite-volume beta claim.
"""
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial
import sympy as S
from check_ym_lifted_directed_strip import rows
from check_ym_mixed_wave_generated import Lift


def jets(rows_,n,flags,velocity):
    out=[defaultdict(Q) for _ in range(3)]
    for i,row in enumerate(rows_):
        for (j,d),v in row.items():
            a=v*(-1 if sum(x*y for x,y in zip(flags,d))%2 else 1)
            for order in range(3):out[order][i,j]+=a*(velocity*d[0])**order/factorial(order)
    return [S.SparseMatrix(len(rows_),n,{k:S.Rational(v) for k,v in a.items() if v}) for a in out]


def mul(a,b):
    return [sum((a[i]*b[j-i] for i in range(j+1)),S.zeros(a[0].rows,b[0].cols)) for j in range(3)]
def add(a,b):return [x+y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def sharp(a):return [(-1)**j*x.T for j,x in enumerate(a)]
def inv(a):
    g=a[0].inv(method='DM');return [g,-g*a[1]*g,g*a[1]*g*a[1]*g-g*a[2]*g]
def eq(a,b):return all(x==y for x,y in zip(a,b))
def const(a):return [a,S.zeros(*a.shape),S.zeros(*a.shape)]


def run():
    U,V,A,B=rows(Lift(1));sites=list(product((0,1),repeat=4));alias=[S.zeros(64) for _ in range(3)]
    for n in sites:
        a=jets(A,45,n,Q(1,2));b=jets(B,4,n,Q(1,2));h=mul(sharp(a),a);g=inv(h)
        assert eq(mul(h,g),const(S.eye(45)))
        T=mul(mul(g,sharp(a)),b);F=sub(b,mul(a,T));K=mul(sharp(F),F)
        E=[S.zeros(64,4) for _ in range(3)]
        for i,x in enumerate(sites):
            for j in range(4):
                for order in range(3):E[order][4*i+j,j]=S.Rational((-1)**sum(a*b for a,b in zip(x,n)),4)*S.Rational(x[0],2)**order/factorial(order)
        alias=add(alias,mul(mul(E,K),sharp(E)))
        print('exact alias kernel',n,flush=True)
    u=jets(U,45,(0,)*4,Q(1));v=jets(V,4,(0,)*4,Q(1));H=mul(mul(sharp(u),alias),u);B2=mul(mul(sharp(u),alias),v);g=inv(H);T=mul(g,B2)
    assert eq(mul(H,g),const(S.eye(45)))
    w=mul(sub(v,mul(u,T)),const(S.eye(4)[:,1]))
    coeffs=[];reconstructed=[S.zeros(64,1) for _ in range(3)]
    for n in sites:
        E=[S.zeros(64,4) for _ in range(3)]
        for i,x in enumerate(sites):
            for j in range(4):
                for order in range(3):E[order][4*i+j,j]=S.Rational((-1)**sum(a*b for a,b in zip(x,n)),4)*S.Rational(x[0],2)**order/factorial(order)
        q=[x/4 for x in mul(sharp(E),w)]
        coeffs.append(q);reconstructed=add(reconstructed,mul(E,[4*x for x in q]))
        if any(x!=S.zeros(4,1) for x in q):print('exact nonzero alias',n,[list(x) for x in q],flush=True)
    assert eq(w,reconstructed)
    active=[n for n,q in zip(sites,coeffs) if any(x!=S.zeros(4,1) for x in q)]
    print('exact active aliases',active,'zero',len(sites)-len(active),flush=True)
    print('PASS exact external Taylor alias support and reconstruction',flush=True)
    return coeffs
if __name__=='__main__':run()
