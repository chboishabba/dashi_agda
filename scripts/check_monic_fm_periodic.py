"""Original two-periodic monic overlap: explicit bar comparison and PD defect.
Brox CP087-O / RA220; standard matrix factorization and normalized bar.
This is a module comparison, NOT a substitute for the filtered FM producer.
"""
from itertools import product
from math import comb, factorial
from random import Random
from sympy import symbols, expand, rem, Poly

X,Z,T=symbols('X Z T')

def normal(p,g):return rem(expand(p),X**g-Z**g,X)
def Q(j):return sum(X**(j-1-i)*Z**i for i in range(j))
def add(A,B,s=1):
    R=A.copy()
    for k,v in B.items():R[k]=R.get(k,0)+s*v
    return R

def clean(A,g):return {w:v for w,a in A.items() if (v:=normal(a,g))!=0 and all(w)}
def mul(A,c,g):return clean({w:v*c for w,v in A.items()},g)
def bar(w,g):
    if not w:return {}
    R={w[1:]:X**w[0]}
    for i in range(len(w)-1):
        carry,j=divmod(w[i]+w[i+1],g)
        R=add(R,{w[:i]+(j,)+w[i+2:]:Z**(g*carry)},(-1)**(i+1))
    R=add(R,{w[:-1]:Z**w[-1]},(-1)**len(w))
    return clean(R,g)
def d(A,g):
    R={}
    for w,v in A.items():R=add(R,mul(bar(w,g),v,g))
    return clean(R,g)
def contraction(A,g):
    R={}
    for w,v in A.items():
        for (i,),c in Poly(normal(v,g),X).terms():
            if i:R=add(R,{(i,)+w:c})
    return clean(R,g)
def projection(w,g):
    if len(w)==0:return 1
    if len(w)==1:return Q(w[0])
    i,j=w[:2];c=X**(i+j-g) if i+j>=g else 0
    if len(w)==2:return c
    if len(w)==3:return c*Q(w[2])
    raise ValueError('scope <=3')
def pi(A,g):return normal(sum(v*projection(w,g) for w,v in A.items()),g)
def inclusion(g,n):
    A={():1}
    for k in range(1,n+1):A=contraction(mul(A,X-Z if k%2 else Q(g),g),g)
    return A

def homotopy(w,g,cache):
    if w in cache:return cache[w]
    R=add({w:1},mul(inclusion(g,len(w)),projection(w,g),g),-1)
    if w:
        for v,c in bar(w,g).items():R=add(R,mul(homotopy(v,g,cache),c,g),-1)
    cache[w]=contraction(clean(R,g),g);return cache[w]

def check():
    checks=0;rng=Random(369)
    for g in (2,3,4,5,7,25):
        H={}
        for n in range(4):
            I=inclusion(g,n);assert pi(I,g)==1;checks+=1
            if n:
                a=X-Z if n%2 else Q(g)
                assert d(I,g)==mul(inclusion(g,n-1),a,g);checks+=1
                words=list(product(range(1,g),repeat=n)) if g<=5 else [tuple(rng.randrange(1,g) for _ in range(n)) for _ in range(12)]
                for w in words:
                    assert pi(bar(w,g),g)==normal(a*projection(w,g),g);checks+=1
                    if n<=2:
                        r=d(homotopy(w,g,H),g)
                        for v,c in bar(w,g).items():r=add(r,mul(homotopy(v,g,H),c,g))
                        assert clean(r,g)==clean(add({w:1},mul(I,projection(w,g),g),-1),g);checks+=1
        # Original second evaluation X=ZT yields a*b=Z^g*f_T, not zero
        # in the PD envelope. Retain the conormal e_T to uncurve it.
        a=Z*(T-1);b=Z**(g-1)*sum(T**j for j in range(g));f=T**g-1
        assert expand(a*b-Z**g*f)==0;checks+=1
        S=Z**4*sum(T**i for i in range(5));C=sum(T**(g*i) for i in range(5));L=Z**(4*g)*C
        phi=lambda x:x.subs({Z:Z**5,T:T**5},simultaneous=True)
        assert expand(phi(a)-S*a)==0;assert expand(phi(f)-C*f)==0
        assert expand(phi(b)*S-L*b)==0;assert expand(Z**(5*g)*C-L*Z**g)==0;checks+=4
        # Differential on exterior e,e_T and divided-power y:
        # de=a, de_T=f, dy=b e-Z^g e_T. The last two Frobenius
        # identities certify the polynomial semilinear chain lift on y.
        assert expand(a*b-Z**g*f)==0;checks+=1
    print('PASS',checks,'periodic/bar, homotopy, curvature and Frobenius identities')
    # A second, integral obstruction: phi(f_T) belongs to 5R but not
    # 5 f_T R at the actual target cutoff J=6, modulus 125. The coefficient
    # of gamma_5(f_T) in phi(f_T) is 5!, whereas multiplication by 5 f_T
    # reaches that coefficient only as 25 times a gamma_4 coefficient.
    phi_pd=[comb(5,j)*factorial(j) for j in range(1,6)]
    assert all(c%5==0 for c in phi_pd)
    assert phi_pd[-1]==120 and phi_pd[-1]%25!=0
    assert not any(25*t%125==120 for t in range(125))
    print('PASS 3 integral divided-Frobenius obstruction controls')

if __name__=='__main__':check()
