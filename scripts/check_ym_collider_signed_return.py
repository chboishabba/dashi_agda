#!/usr/bin/env python3
"""PM37-39: original CMS replay, Higgs determinant audit, signed affine return.
Finite mathematical checks, not a new physical Higgs prediction or mass gap.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from random import Random
import argparse, csv, json, math
import numpy as np
import sympy as S

N=0
def ck(b):
    global N
    assert bool(b)
    N+=1

def cms(root):
    f=root/'logs/research/w3_frozen_3205d74_t43_comparison_20260513.json'
    g=root/'scripts/data/hepdata/ins2079374_Covariance_phistar_mass_50-76_over_mass_76-106_t44.csv'
    rows=json.loads(f.read_text())['perBin']
    p=np.array([b['prediction'] for b in rows]); d=np.array([b['data'] for b in rows])
    x=np.array([b['phiStar'] for b in rows]); lookup={}
    for row in csv.reader(g.read_text().splitlines()):
        try: a,b,z=float(row[0]),float(row[3]),float(row[6])
        except (ValueError,IndexError): continue
        lookup.setdefault((a,b),z)
    C=np.array([[lookup[a,b] for b in x] for a in x]); np.linalg.cholesky(C)
    B=np.column_stack([p,p*np.log(x)]); r=d-p
    def sq(v,A): return float(v@np.linalg.solve(A,v))
    def fit(r,B,C): return np.linalg.solve(B.T@np.linalg.solve(C,B),B.T@np.linalg.solve(C,r))
    base=sq(r,C); ck(abs(base-38.81734411729611)<1e-8)
    print('CMS frozen',base,base/len(r))
    for k in (1,2):
        X=B[:,:k]; b=fit(r,X,C); e=r-X@b
        ck(np.linalg.norm(X.T@np.linalg.solve(C,e))<1e-6)
        ck(abs(base-sq(e,C)-sq(X@b,C))<1e-8)
        print('CMS in sample',k,b.tolist(),sq(e,C),sq(e,C)/(len(r)-k))
    for parity in (0,1):
        T=np.arange(parity,len(r),2); H=np.arange(1-parity,len(r),2)
        Ct=C[np.ix_(T,T)]; cross=C[np.ix_(H,T)]
        L=np.linalg.solve(Ct,cross.T).T; V=C[np.ix_(H,H)]-L@cross.T
        y=r[H]-L@r[T]; ck(abs(base-sq(r[T],Ct)-sq(y,V))<1e-8)
        for k in (1,2):
            X=B[:,:k]; b=fit(r[T],X[T],Ct); E=X[H]-L@X[T]
            e=y-E@b; A=X[T].T@np.linalg.solve(Ct,X[T])
            Vpred=V+E@np.linalg.solve(A,E.T); np.linalg.cholesky(Vpred)
            ck(abs(sq(e,V)+sq(r[T]-X[T]@b,Ct)-sq(r-X@b,C))<1e-8)
            print('CMS alternating',parity,k,'base',sq(y,V),'corrected',sq(e,V),'predictive',sq(e,Vpred))

def higgs():
    a=S.Rational(1526,13471); b=S.Rational(1616,13471); c=S.Rational(238495303,76582635)
    rho2=b*b/(a*c); rho=S.sqrt(rho2); D=1-rho2
    G=S.Matrix([[1,rho,0],[rho,1,0],[0,0,D]])
    H=S.diag(8,8,6); z=S.symbols('z')
    ck(S.simplify(G.det()-D**2)==0)
    ck(S.simplify((H-z*G).det()-(8-z*(1+rho))*(8-z*(1-rho))*(6-z*D))==0)
    ck(S.simplify(H.det()/G.det()-384/D**2)==0)
    m0=(1+math.sqrt(5))/2*246.22/math.pi; m=125.065; sig=.088
    dd=float(D); rr=float(rho)
    eig=[8/(1+rr),8/(1-rr),6/dd]
    masses=sorted(m0*math.sqrt(v)/384**(1/6) for v in eig)
    ck(abs(math.prod(masses)**(1/3)-m0*dd**(-1/3))<1e-10)
    ck(min(masses)<m0<max(masses)); ck(dd**4<1)
    # Exact scalar Schur monotonicity and original metric mass-square units.
    A,B,C,t=S.symbols('A B C t',real=True)
    F=A-t-B**2/(C-t)
    ck(S.simplify(S.diff(F,t)+1+B**2/(C-t)**2)==0)
    ck(S.simplify((A-B**2/C)-t-F-t*B**2/(C*(C-t)))==0)
    print('Higgs',m0,m0*dd**(1/3),m0*dd**(-1/3),'conditional poles',masses,'required det H ratio',dd**4)
    print('Higgs delta mass square',m0*m0-m*m,'Z-1',(m0/m)**2-1,'one sigma square window',2*m*sig-sig*sig,2*m*sig+sig*sig)

# Original affine quotient: a remaining interaction character becomes a
# signed coset character. Group it BEFORE taking any absolute value.
def reduce(mask,basis):
    sign=1
    for p,(row,bit) in sorted(basis.items(),reverse=True):
        if mask>>p&1: mask^=row; sign*=(-1)**bit
    return mask,sign

def chi(a,x): return (-1)**((a&x).bit_count()&1)
def prod(xs):
    out=Q(1)
    for x in xs: out*=x
    return out

def charge_return():
    rng=Random(369)
    for n in range(2,6):
        for trial in range(16):
            # Quotient coordinates after actual affine exterior restriction.
            # Rational tanh values correspond to positive exponential factors.
            t=[Q(rng.randrange(-5,6),7) for _ in range(n)]
            rows=rng.sample([a for a in range(1,1<<n) if a.bit_count()>1],min(5,(1<<n)-n-1))
            w=[Q(rng.randrange(-4,5),6) for _ in rows]
            def mu(a): return prod(t[i] for i in range(n) if a>>i&1)
            terms=[]
            for j in range(1<<len(rows)):
                mask=0; v=Q(1)
                for i,a in enumerate(rows):
                    if j>>i&1: mask^=a; v*=w[i]
                terms.append((mask,v))
            D=sum(v*mu(a) for a,v in terms); ck(D>0)
            law=[prod(1+t[i]*chi(1<<i,x) for i in range(n))*prod(1+b*chi(a,x) for a,b in zip(rows,w)) for x in range(1<<n)]
            ck(sum(law)==(1<<n)*D)
            for U in range(1<<n):
                exact=sum(v*chi(U,x) for x,v in enumerate(law))/sum(law)
                num=sum(v*mu(U^a) for a,v in terms)
                ret=sum(v*mu(U^a)*(1-mu(U&a)**2) for a,v in terms)
                ck(exact==num/D==mu(U)+ret/D)
                ck(abs(exact-mu(U))<=sum(abs(v*mu(U^a))*(1-mu(U&a)**2) for a,v in terms)/D)
            # The complete signed consumer has the same exact return.
            f=[Q(rng.randrange(-3,4),2) for _ in range(1<<n)]
            exact=sum(v*f[x] for x,v in enumerate(law))/sum(law)
            coeff=[sum(f[x]*chi(U,x) for x in range(1<<n))/(1<<n) for U in range(1<<n)]
            ck(exact==sum(coeff[U]*sum(v*mu(U^a) for a,v in terms)/D for U in range(1<<n)))
    # Affine sign cancellation even when raw couplings are large.
    # x0+x1=1 implies chi_1=-chi_2, so equal interactions cancel.
    basis={1:(3,1)}; ck(reduce(1,basis)==(1,1)); ck(reduce(2,basis)==(1,-1))
    for j in range(1,9):
        for x in (1,2): ck(j*chi(1,x)+j*chi(2,x)==0)
    # Rank-one insertion weight: independent row halves affine volume.
    for v in range(1,30):
        p=Q(v,v+2); ck(p==Q(v+1-1,v+1+1)); ck(p<Q(v,v+1))

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1]); ap.add_argument('--skip-cms',action='store_true'); args=ap.parse_args()
    if not args.skip_cms: cms(args.root)
    higgs(); charge_return(); print(N,'checks PASS')
