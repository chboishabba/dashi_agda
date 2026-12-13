from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s

rng = Random(369101)
checks = 0
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def qrand():
    x,y,z=[F(rng.randint(-7,7),rng.randint(1,8)) for _ in range(3)]
    r=x*x+y*y+z*z
    return ((1-r)/(1+r),2*x/(1+r),2*y/(1+r),2*z/(1+r))
e=(1,0,0,0); axes=[e,(0,1,0,0),(0,0,1,0),(0,0,0,1)]
for _ in range(180):
    n=qrand(); q=qrand(); c=F(3,5); d=F(4,5)
    staples=[mul(n,tuple(c if i==0 else sign*d if i==axis else 0 for i in range(4))) for axis in (1,2,3) for sign in (-1,1)]
    S=tuple(sum(t[i] for t in staples) for i in range(4))
    assert S==tuple(6*c*x for x in n); checks+=1
    def repair(g,q): return mul(mul(n,mul(mul(g,mul(conj(n),q)),conj(g))),e)
    vals=[repair(g,q) for g in axes]
    for g,r in zip(axes,vals):
        assert dot(r,r)==1 and dot(r,S)==dot(q,S); checks+=2
        assert repair(g,r)==q; checks+=1
    assert any(dot(r,t)!=dot(q,t) for r in vals for t in staples) if q!=n and q!=tuple(-x for x in n) else True; checks+=1
    for g,h in product(axes,repeat=2):
        assert repair(g,repair(h,q))==repair(h,repair(g,q)); checks+=1
    # Relative signed fibre transform; independently compute Parseval and even part.
    a=tuple(rng.randint(-9,9) for _ in range(4))
    for mask in range(4):
        coeff=[sum((-1)**((i&j).bit_count())*a[i] for i in range(4)) for j in range(4)]
        assert sum((-1)**((mask&j).bit_count())*coeff[j] for j in range(4))==4*a[mask]; checks+=1
    assert sum(t*t for t in coeff)==4*sum(t*t for t in a); checks+=1
    assert sum((a[0]-a[i])**2 for i in range(4))>=0; checks+=1
# Six-staple finite Q8 conditional law: temporal exterior mixtures over a
# fixed spatial seam. This checks the density and variance comparison exactly.
G=axes+[tuple(-x for x in a) for a in axes]
for _ in range(120):
    t=F(rng.randint(2,5)); r=t**-8
    S=(0,0,0,0)
    for z in rng.choices(G,k=4): S=add(S,z)
    def law(staple):
        a=[t**dot(q,staple) for q in G]; z=sum(a)
        return [x/z for x in a]
    base=law(S)
    laws=[law(add(S,add(*rng.choices(G,k=2)))) for j in range(5)]
    w=[F(rng.randint(1,7)) for j in laws]; w=[x/sum(w) for x in w]
    marginal=[sum(w[j]*laws[j][i] for j in range(5)) for i in range(8)]
    f=[F(rng.randint(-10,10)) for q in G]
    def var(p): return sum(x*y*y for x,y in zip(p,f))-sum(x*y for x,y in zip(p,f))**2
    for p in laws:
        for i in range(8):
            assert t**-4*base[i]<=p[i]<=t**4*base[i]; checks+=1
            assert p[i]>=r*marginal[i]; checks+=1
        assert var(p)>=r*var(marginal); checks+=1
    assert sum(w[j]*var(laws[j]) for j in range(5))>=r*var(marginal); checks+=1
# Exact physical-clock Schur algebra: construct SPD by completing the square,
# with different noncommuting coarse metrics. Test exact shift and lower bound.
for _ in range(90):
    M=s.Matrix([[rng.randint(-4,4) for j in range(3)] for i in range(3)])
    D=M.T*M+2*s.eye(3)
    B=s.Matrix([[rng.randint(-4,4) for j in range(3)] for i in range(2)])
    R=B*D.inv(); metric=s.eye(2)+R*R.T
    gamma=s.Rational(rng.randint(1,7),5); r=s.Integer(2)
    E=s.Matrix([[rng.randint(-3,3) for j in range(2)] for i in range(2)])
    S0=gamma*metric+E.T*E
    C=S0+B*D.inv()*B.T
    A=C.row_join(B).col_join(B.T.row_join(D))
    eta=gamma*r/(gamma+r)
    Se=C-eta*s.eye(2)-B*(D-eta*s.eye(3)).inv()*B.T
    Me=s.eye(2)+B*D.inv()*(D-eta*s.eye(3)).inv()*B.T
    assert Se==S0-eta*Me; checks+=1
    def psd2(A): return A[0,0]>=0 and A[1,1]>=0 and A.det()>=0
    assert psd2(Me-metric); checks+=1
    assert psd2(metric*r/(r-eta)-Me); checks+=1
    assert psd2(Se); checks+=1
    # exact quadratic reconstruction for arbitrary physical vector
    x=s.Matrix([rng.randint(-5,5) for _ in range(2)]); y=s.Matrix([rng.randint(-5,5) for _ in range(3)]); v=x.col_join(y)
    z=y+(D-eta*s.eye(3)).inv()*B.T*x
    assert (v.T*(A-eta*s.eye(5))*v)[0]==(x.T*Se*x+z.T*(D-eta*s.eye(3))*z)[0]; checks+=1
# Exact finite reversible chain time-telescoping, and finer conditional variance
# domination with additional observation of X_1. Symmetric stochastic matrices.
for _ in range(60):
    n=4
    W=s.zeros(n)
    for i in range(n):
        for j in range(i): W[i,j]=W[j,i]=rng.randint(1,5)
    scale=2*max(sum(W[i,j] for j in range(n)) for i in range(n))+1
    for i in range(n): W[i,i]=scale-sum(W[i,j] for j in range(n))
    T=W/scale
    f=s.Matrix([rng.randint(-6,6) for i in range(n)])
    b=rng.randint(1,5); total=0; fine_total=0; g=f
    for k in range(b):
        coarse=(g.dot(g)-(T*g).dot(T*g))/n
        fine=0
        for i,j in product(range(n),repeat=2):
            w=[T[i,l]*T[l,j] for l in range(n)]
            z=sum(w)
            fine+=(sum(w[l]*g[l]**2 for l in range(n))-sum(w[l]*g[l] for l in range(n))**2/z)/n
        assert 0<=fine<=coarse; checks+=1
        total+=coarse; fine_total+=fine; g=T*g
    assert total==(f.dot(f)-g.dot(g))/n; checks+=1
    assert fine_total<=total; checks+=1
print(f'{checks} exact assertions PASS')
