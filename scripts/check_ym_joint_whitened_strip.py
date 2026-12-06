#!/usr/bin/env python3
"""Directed rational bounds on actual composed averaged relative Bloch symbols.
Uses the previously proved real lower bound H_j >= I/48.
No directed floating loop sample or continuum sign claim.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import isqrt
from check_ym_lifted_directed_strip import rows, coeff, clean, add
from check_ym_mixed_wave_generated import Lift


def compose(A, B):
    out=[]
    for a in A:
        c=defaultdict(Q)
        for (i,r),v in a.items():
            for (j,s),w in B[i].items(): c[j,add(r,s)]+=v*w
        out.append(clean(c))
    return out


def ceil_sqrt(x):
    # A rational upper bound on sqrt(x), rounded upward to billionths.
    n=(x.numerator*10**18+x.denominator-1)//x.denominator
    r=isqrt(n)
    return Q(r+(r*r<n),10**9)


def rowcol(C, sigma=Q(0), difference=False):
    r=defaultdict(Q);c=defaultdict(Q)
    for (i,j,d),v in C.items():
        t=sigma*sum(map(abs,d));assert t<1
        # exp(t)<=1/(1-t), exp(t)-1<=t/(1-t), exact rational.
        z=abs(v)*(t if difference else 1)/(1-t)
        r[i]+=z;c[j]+=z
    return ceil_sqrt(max(r.values(),default=0)*max(c.values(),default=0))


def bound(A,D,sigma):
    # At each real k whiten independently the A columns and the projected D
    # columns. The actual joint column matrix is an isometry at real k.
    # R1,R2 <= sqrt(48)<7, ||A^+D||<=7||D||.
    a=rowcol(A,sigma,True);d=rowcol(D,sigma,True);d0=rowcol(D)
    eps=7*a+7*d+49*a*d0
    return eps


def find(A,D):
    # Largest width on a fixed rational grid satisfying eps<=1/5,
    # so 2 eps + eps^2 <= 11/25 <1/2.
    lo,hi=0,100000
    while hi-lo>1:
        m=(hi+lo)//2
        if bound(A,D,Q(m,10**9))<=Q(1,5):lo=m
        else:hi=m
    assert lo>0 and bound(A,D,Q(lo,10**9))<=Q(1,5)
    assert bound(A,D,Q(lo+1,10**9))>Q(1,5)
    return Q(lo,10**9)


def run():
    _,_,A,B=rows(Lift(2));U,V,_,_=rows(Lift(1))
    D=compose(B,U);E=compose(B,V)
    a,d,e=map(coeff,(A,D,E));s=find(a,d);eps=bound(a,d,s)
    # For real k, joint preconditioner L = [R1, -A^+ D R2; 0,R2].
    # Bound ||L|| <= 14 + 49 ||D|| (triangle), so ||H_full^-1|| <= ||L||^2/(1-2eps-eps^2).
    L=14+49*rowcol(d);hfull=L*L/(1-2*eps-eps*eps)
    h2=Q(48)/(1-2*eps-eps*eps)
    assert h2<96
    old=Q(1,15851508793344000)
    print('actual composed A,D,E terms',len(a),len(d),len(e),flush=True)
    print('real norm upper A,D,E',*(str(rowcol(x)) for x in (a,d,e)),flush=True)
    print('strip',s,float(s),'relative perturbation',eps,float(eps),flush=True)
    print('H2 inverse upper',h2,float(h2),'joint raw inverse upper',hfull,float(hfull),flush=True)
    print('strip improvement lower factor',s/old,float(s/old),flush=True)
    # Also certify a useful normalized complex projection bound for any mark.
    # C(z)=W(z)L(k); C^sharp C near I, ||C||,||C^sharp||<=1+eps.
    projection=(1+eps)**2/(1-2*eps-eps*eps)
    print('joint complex curvature projector upper',projection,float(projection),flush=True)
    print('PASS exact directed two-depth flat joint reference strip',flush=True)
    return s,eps,hfull,projection
if __name__=='__main__':run()
