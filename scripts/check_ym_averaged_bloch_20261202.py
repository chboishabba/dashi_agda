from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, combinations
import sympy as S

D=4; Z=(0,)*D; axes=range(D); offsets=list(product((0,1),repeat=D))
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def minus(a,b): return tuple(x-y for x,y in zip(a,b))
def step(x,i): return tuple(v+(j==i) for j,v in enumerate(x))
def label(x,i): return tuple(v//2 for v in x),tuple(v%2 for v in x),i
def tree(p,i): return p[i]==0 and all(p[j]==0 for j in range(i+1,D))
def selected(p,i): return p[i]==1 and all(p[j]==0 for j in axes if j!=i)
FREE=[(p,i) for p in offsets for i in axes if not tree(p,i) and not selected(p,i)]
FID={v:k for k,v in enumerate(FREE)}
def clean(d): return {k:v for k,v in d.items() if v}
# Average of translated two-link paths in the existing root-tree relative chart.
# Internal endpoint tree connectors are identity, every path has one W0 crossing.
C=[]
for i in axes:
    row=defaultdict(Q)
    for p in offsets:
        for x in (p,step(p,i)):
            r,z,j=label(x,i)
            if (z,j) in FID: row[FID[z,j],r]+=Q(1,16)
    C.append(clean(row))
RF=[]; RJ=[]; RA=[]
for p in offsets:
    for i,j in combinations(axes,2):
        f=defaultdict(Q); w=defaultdict(Q)
        for x,k,sgn in ((p,i,1),(step(p,i),j,1),(step(p,j),i,-1),(p,j,-1)):
            r,z,k=label(x,k)
            if (z,k) in FID: f[FID[z,k],r]+=sgn
            if z[k]==1: w[k,r]+=sgn
        f,w=clean(f),clean(w)
        a=defaultdict(Q,f)
        for (k,r),v in w.items():
            for (l,s),u in C[k].items(): a[l,plus(r,s)]-=v*u
        RF.append(f); RJ.append(w); RA.append(clean(a))

def gram(A,B):
    out=defaultdict(Q)
    for a,b in zip(A,B):
        for (i,r),v in a.items():
            for (j,s),u in b.items(): out[i,j,minus(s,r)]+=v*u
    return clean(out)
H=gram(RA,RA); B=gram(RA,RJ); K=gram(RJ,RJ)

def symbol(C,n,m,flags):
    A=S.zeros(n,m)
    for (i,j,r),v in C.items(): A[i,j]+=S.Rational(v.numerator,v.denominator)*(-1 if sum(a*b for a,b in zip(flags,r))%2 else 1)
    return A

def rowbound(C,n):
    rows=[Q(0)]*n
    for (i,j,r),v in C.items(): rows[i]+=abs(v)
    return max(rows)

def taylor(C,n,m,order):
    # Formal imaginary external momentum s=i*t. Exp(r*s) Taylor is rational.
    from math import factorial
    out=[S.zeros(n,m) for _ in range(order+1)]
    for (i,j,r),v in C.items():
        for k in range(order+1): out[k][i,j]+=S.Rational(v.numerator,v.denominator)*S.Rational(r[0]**k,factorial(k))
    return out


def positive_integer(M):
    den=S.ilcm(*(v.q for v in M)); a=[[int(den*M[i,j]) for j in range(M.cols)] for i in range(M.rows)]
    prev=1; n=len(a)
    for k in range(n):
        pivot=a[k][k]
        if pivot<=0: return False
        for i in range(k+1,n):
            for j in range(i,n):
                a[i][j],rem=divmod(pivot*a[i][j]-a[i][k]*a[k][j],prev)
                assert rem==0
        for i in range(k+1,n):
            for j in range(k+1,i): a[i][j]=a[j][i]
        prev=pivot
    return True


def main():
    assert len(FREE)==45 and len(RA)==96
    assert all(H[j,i,tuple(-x for x in r)]==v for (i,j,r),v in H.items())
    print('exact Laurent H/B/K terms',len(H),len(B),len(K))
    print('H absolute row bound',rowbound(H,45))
    # Finite exact spectral comparator; lower bound 1/48 is analytic all p from filling.
    for flags in product((0,1),repeat=D):
        h=symbol(H,45,45,flags); b=symbol(B,45,4,flags); k=symbol(K,4,4,flags)
        assert positive_integer(48*h-S.eye(45))
        schur=k-b.T*h.inv(method="DM")*b
        grad=S.Matrix([-2*f for f in flags]); assert schur*grad==S.zeros(4,1)
    print('16 exact finite spectral and Ward checks PASS')
    # actual transverse low momentum second/fourth coefficient via exact inverse recurrence.
    order=4; hs=taylor(H,45,45,order); bs=taylor(B,45,4,order); ks=taylor(K,4,4,order)
    inv=hs[0].inv(method="DM"); u=S.eye(4)[:,2]; xs=[]
    for n in range(order+1):
        rhs=bs[n]*u-sum((hs[j]*xs[n-j] for j in range(1,n+1)),S.zeros(45,1)); xs.append(inv*rhs)
    coefficients=[]
    for n in range(order+1):
        value=(u.T*ks[n]*u)[0]-sum(((-1)**j*(u.T*bs[j].T*xs[n-j])[0] for j in range(n+1)),S.Integer(0))
        coefficients.append(S.expand(value*S.I**n))
    assert coefficients[:4]==[0,0,1,0]
    print('exact averaged transverse taylor through t^4:',coefficients)
    print('PASS actual averaged quadratic source, not quantum sign')

if __name__=='__main__': main()
