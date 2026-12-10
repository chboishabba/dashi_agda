"""Classical lattice nearest plane, Mahler/Strassmann, finite-field descent.
DASHI whole-programme diagnostics, not global Skolem or Clay proofs.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial
import random
import sympy as S


def vp(x,p):
    x=Q(x)
    if not x: return float('inf')
    a,b=abs(x.numerator),x.denominator; v=0
    while a%p==0: a//=p; v+=1
    while b%p==0: b//=p; v-=1
    return v


def local_certificate(U,l,v,p,h):
    d=U.rows; A=U-S.eye(d)
    assert h* (p-1)>1 and all(int(a)%p**h==0 for a in A)
    c=[int((l*A**j*v)[0]) for j in range(d)]
    if not any(c): return None
    mu=min(vp(x,p) for x in c)
    N=mu*(p-1)//(h*(p-1)-1)
    # Truncated Mahler series, exact rational Taylor coefficients.
    t=S.Symbol('t'); f=S.Poly(0,t); b=S.Poly(1,t)
    for j in range(N+1):
        f+=b*int((l*A**j*v)[0])
        b=b*S.Poly(t-j,t)/S.Integer(j+1)
        b=S.Poly(b,t)
    vals=[vp(f.nth(j),p) for j in range(N+1)]
    m=min(vals); assert m<=mu
    return N,max(j for j,a in enumerate(vals) if a==m),f,mu


def test_recurrences():
    rng=random.Random(369); cases=checks=0
    for p,h in [(2,2),(3,1),(5,1),(7,1)]:
        for d in (1,2,3):
            for _ in range(8):
                U=S.eye(d)+p**h*S.Matrix(d,d,lambda i,j:rng.randint(-2,2))
                l=S.Matrix(1,d,lambda i,j:rng.randint(-3,3)); v=S.Matrix(d,1,lambda i,j:rng.randint(-3,3))
                result=local_certificate(U,l,v,p,h)
                if result is None:
                    assert all((l*U**i*v)[0]==0 for i in range(2*d)); continue
                N,k,f,mu=result
                assert k<=N
                for n in range(12):
                    assert vp(Q(int((l*U**n*v)[0]))-Q(f.eval(n)),p)>mu
                    checks+=1
                cases+=1
    # Non-diagonalizable example: n(n-1) times 9, exactly two roots.
    U=S.Matrix([[1,3,0],[0,1,3],[0,0,1]])
    N,k,_,_=local_certificate(U,S.Matrix([[1,0,0]]),S.Matrix([0,0,2]),3,1)
    assert k==2
    return cases,checks,(N,k)


def nearest_plane(B,y):
    gs=[]
    for j in range(B.cols):
        v=B[:,j]
        for g in gs: v=v-g*(g.dot(v)/g.dot(g))
        gs.append(v)
    r=y.copy(); x=S.zeros(B.rows,1)
    for j in reversed(range(B.cols)):
        a=gs[j].dot(r)/gs[j].dot(gs[j]); k=int(S.floor(a+S.Rational(1,2)))
        x+=k*B[:,j]; r-=k*B[:,j]
    bound=sum(g.dot(g) for g in gs)/4
    assert r.dot(r)<=bound
    return x,bound


def test_lattice():
    rng=random.Random(963); n=0
    for d in (1,2,3,4):
        for _ in range(20):
            B=S.eye(d)
            for i in range(d):
                B[i,i]=rng.randint(1,7)
                for j in range(i+1,d):B[i,j]=rng.randint(-9,9)
            y=S.Matrix([S.Rational(rng.randint(-30,30),7) for i in range(d)])
            x,bound=nearest_plane(B,y)
            assert all(t.q==1 for t in B.inv()*x)
            assert bound<=sum(B[:,j].dot(B[:,j]) for j in range(d))/4
            n+=1
    return n


def affine_lattice(rows,d):
    x=S.zeros(d,1); B=S.eye(d)
    for a,e,m in rows:
        c=a*B; e=int(e-(a*x)[0]); U=S.eye(d)
        for j in range(1,d):
            u,v=int(c[0]),int(c[j])
            if not v: continue
            q,r,g=map(int,S.gcdex(u,v)); T=S.eye(d)
            T[0,0]=q; T[j,0]=r; T[0,j]=-v//g; T[j,j]=u//g
            U=U*T; c=c*T
        u=int(c[0]); g=int(S.gcd(u,m))
        if e%g: return None
        k=m//g; w=(e//g*pow(u//g,-1,k))%k if k>1 else 0
        x+=B*U[:,0]*w; B=B*U*S.diag(k,*([1]*(d-1)))
    return x,B


def test_affine():
    rng=random.Random(936); count=compatible=0
    for _ in range(48):
        rows=[(S.Matrix([[rng.randrange(-3,4),rng.randrange(-3,4)]]),rng.randrange(-3,4),m) for m in (4,9)]
        brute=[(i,j) for i,j in product(range(36),repeat=2) if all((int((a*S.Matrix([i,j]))[0])-e)%m==0 for a,e,m in rows)]
        out=affine_lattice(rows,2)
        assert bool(brute)==(out is not None)
        if out:
            x,B=out; assert len(brute)*abs(B.det())==36**2
            assert all(all(t.q==1 for t in B.inv()*(S.Matrix(v)-x)) for v in brute)
            compatible+=1
        count+=1
    return count,compatible


# F_8=F_2[x]/(x^3+x+1), normal/Frobenius trace construction.
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1; a<<=1
        if a&8:a^=11
    return r


def frob(a): return mul(a,a)
def trace(a):return a^frob(a)^frob(frob(a))


def test_descent():
    # F_4 has extension degree 2 = characteristic, so trace(1)=0.
    def m4(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&4:a^=7
        return r
    def f4(a):return m4(a,a)
    assert 1^f4(1)==0 and 2^f4(2)==1
    # Rank-one semilinear action F(v)=c*sigma(v); c=b/sigma(b).
    cases=0
    for size,m,sigma,mm in [(4,2,f4,m4),(8,3,frob,mul)]:
        for b in range(1,size):
            inv=next(i for i in range(1,size) if mm(i,sigma(b))==1)
            c=mm(b,inv)
            def F(v):return mm(c,sigma(v))
            def P(v):
                x=0
                for _ in range(m):x^=v;v=F(v)
                return x
            vals={P(x) for x in range(size)}
            assert vals=={0,b} and F(b)==b
            cases+=1
    return cases

if __name__=='__main__':
    print('SymPy',S.__version__)
    print('recurrence cases, evaluations, Jordan bound:',test_recurrences())
    print('nearest-plane cases:',test_lattice())
    print('affine lattice cases, compatible:',test_affine())
    print('semilinear rank-one cases:',test_descent())
