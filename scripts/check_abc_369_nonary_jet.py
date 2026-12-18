"""Classical Legendre Belyi map, cyclotomic coordinates, and Smith normal form.
DASHI integration: nine divided jets in the native Fin9 address, not 36*9.
Exact local checks, not an ABC bound or an absolute shtuka construction.
"""
from math import comb, gcd, factorial
from fractions import Fraction
from itertools import product
import sympy as s
from sympy.matrices.normalforms import smith_normal_form


def valuation(n,p):
    n=abs(int(n)); assert n
    v=0
    while n%p==0: n//=p; v+=1
    return v


def mat(d,x):
    # coefficients of ((x+t)^d-x^d)^j, j=0..8, in t^0..8
    f=[0]+[comb(d,k)*x**(d-k) for k in range(1,d+1)]+[0]*(8-d)
    cols=[[1]+[0]*8]
    for j in range(8):
        g=cols[-1]; cols.append([sum(f[k]*g[i-k] for k in range(i+1)) for i in range(9)])
    return s.Matrix(cols).T


def jet_checks():
    # Fin9 low trit r, high trit q; ordinary carry and truncation, not C9 wrap.
    checks=0
    for i,j in product(range(9), repeat=2):
        q,r=divmod(i,3); u,v=divmod(j,3)
        q1=q+u+(r+v)//3; r1=(r+v)%3
        assert 3*q1+r1==i+j
        assert (q1<3)==(i+j<9)
        checks+=1
    A=mat(3,1); S=smith_normal_form(A,domain=s.ZZ)
    exps=[valuation(S[i,i],3) for i in range(9)]
    assert exps==[0,0,0,2,3,5,7,9,10]
    assert A.det()==3**36
    assert A.applyfunc(lambda n:n%3)==s.Matrix(9,9,lambda i,j:int(i==3*j))
    # inverse of f=(1+t)^3-1 at origin; coefficients binom(1/3,k)
    for k in range(1,9):
        q=s.binomial(s.Rational(1,3),k)
        assert valuation(q.q,3)-valuation(q.p,3)==k+valuation(factorial(k),3)
    assert all(x.q==1 for x in 3**10*A.inv())
    assert any(x.q!=1 for x in 3**9*A.inv())
    count=0
    for p in (5,7,11,13,17,19,23,29):
        for e in (1,2,3):
            for d in (2,3):
                x=p**e; A=mat(d,x); S=smith_normal_form(A,domain=s.ZZ)
                exp=[valuation(S[i,i],p) for i in range(9)]
                assert sum(exp)==36*(d-1)*e
                assert exp.count(0)==(8//d)+1
                assert max(exp)<=((8*d)-1)*e
                # Exact largest exponent for inverse: column t and its powers.
                maxden=max(valuation(v.q,p) for v in A.inv())
                assert maxden==max(exp)
                count+=1
    return checks,count,exps


def cyclotomic_checks():
    a,b,w=s.symbols('a b w'); mod=w*w+w+1
    red=lambda f:s.rem(s.expand(f),mod,w)
    z=a-w*b; zbar=a-w*w*b; h=a*a+a*b+b*b; C=a*b*(a+b); E=(a-b)*(a+2*b)*(2*a+b)
    assert red(z*zbar-h)==0
    assert red(z**3-zbar**3-3*(w*w-w)*C)==0
    assert red(z**3+zbar**3-E)==0
    assert red((b+w*(a+b))-w*z)==0
    assert s.expand(E**2+27*C**2-4*h**3)==0
    # j=256*h^3/C^2 = -6912*r^3/(r^3-1)^2.
    assert red(256*h**3*(z**3-zbar**3)**2+6912*C**2*z**3*zbar**3)==0
    # Primitive triple: all boundary and reflection denominators are coprime away from 2,3.
    n=0
    for c in range(3,100):
        for a in range(1,c):
            b=c-a
            if gcd(a,b)!=1: continue
            H=a*a+a*b+b*b; C=a*b*c; E=(a-b)*(a+2*b)*(2*a+b)
            assert gcd(H,C)==1
            assert all(p in (2,3) for p in s.factorint(gcd(C,E)))
            assert all(p in (2,3) for p in s.factorint(gcd(H,E)))
            n+=1
    return n

if __name__=='__main__':
    n=cyclotomic_checks(); checks,local,exps=jet_checks()
    print('SymPy',s.__version__,'primitive triples',n,'nonary products',checks,'tame local matrices',local)
    print('wild cubic Smith exponents',exps,'sum',sum(exps),'inverse denominator exponent',max(exps))
