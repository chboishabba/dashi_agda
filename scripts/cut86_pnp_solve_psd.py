"""Verbatim solve_psd from PNP #1548 e59ce11f, cross-branch donor."""
from fractions import Fraction
from math import lcm

def solve_psd(G,b,B,target=None):
    """Fraction-free augmented PSD elimination; reject low gain before backsolve.
    Positive pivots and exact signed divisions retain the original span.
    G may be rational; the production weighted Gram has integer entries.
    """
    n=len(b)
    B.pay('ternary_block_scale',n*n+n)
    L=lcm(*(Fraction(z).denominator for row in G for z in row))
    D=lcm(*(Fraction(z).denominator for z in b))
    A=[[int(L*Fraction(z)) for z in row] for row in G]
    c=[int(D*Fraction(z)) for z in b];I=list(range(n));history=[]
    prev=1;residual=0
    def exact_div(x,d):
        q,r=divmod(x,d)
        assert r==0 and q*d==x
        return q
    while I:
        B.pay('ternary_block_pivot',len(I)**2)
        j=next((j for j,a in enumerate(A) if a[j]>0),None)
        if j is None:
            assert not any(c) and not any(z for row in A for z in row)
            break
        p=A[j][j];J=[i for i in range(len(I)) if i!=j]
        history.append((I[j],p,c[j],[(I[i],A[j][i]) for i in J]))
        B.pay('ternary_block_eliminate',len(J)**2+len(J)+1)
        residual=exact_div(p*residual-c[j]*c[j],prev)
        nc=[exact_div(p*c[i]-A[i][j]*c[j],prev) for i in J]
        A=[[exact_div(p*A[i][k]-A[i][j]*A[j][k],prev) for k in J] for i in J]
        c=nc;I=[I[i] for i in J];prev=p
    num=-L*residual;den=D*D*prev
    assert num>=0 and den>0
    B.pay('ternary_block_gain')
    if target is not None:
        t=Fraction(target)
        if num*t.denominator<t.numerator*den:
            B.pay('ternary_block_gain_refusal')
            return None
    y=[Fraction(0)]*n
    for j,p,v,row in reversed(history):
        B.pay('ternary_block_backsolve',1+len(row))
        y[j]=Fraction(v-sum(z*y[i] for i,z in row),p)
    x=[Fraction(L,D)*z for z in y]
    B.pay('ternary_block_verify',n*n+n)
    assert all(sum(a*z for a,z in zip(row,x))==v for row,v in zip(G,b))
    assert sum(a*z for a,z in zip(b,x))==Fraction(num,den)
    return x

