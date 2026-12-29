from fractions import Fraction as F
from itertools import product

# Finite product law with a nontrivial quotient, correlated marks, and
# conditional independent fibres. Exact signed covariance / ANOVA identity.
checks=0
for m in range(2, 18):
    pO={0:F(1,m),1:F(m-1,m)}
    p=lambda o,e,x: (F(1+o+e,m+3) if x==1 else 1-F(1+o+e,m+3))
    rows=[(o,x,y,pO[o]*p(o,0,x)*p(o,1,y)) for o,x,y in product(range(2),(-1,1),(-1,1))]
    A=lambda o,x,y: 2*o+3*x-5*y
    G=lambda o,x,y: (o+2*x-y)*(2*o-x+3*y)
    EA=sum(w*A(o,x,y) for o,x,y,w in rows)
    EG=sum(w*G(o,x,y) for o,x,y,w in rows)
    cov=sum(w*(A(o,x,y)-EA)*(G(o,x,y)-EG) for o,x,y,w in rows)
    outer=inner=anova=F(0)
    for o in range(2):
        cond=[(x,y,w/pO[o]) for z,x,y,w in rows if z==o]
        a=sum(w*A(o,x,y) for x,y,w in cond);g=sum(w*G(o,x,y) for x,y,w in cond)
        outer+=pO[o]*(a-EA)*(g-EG)
        inner+=pO[o]*sum(w*(A(o,x,y)-a)*(G(o,x,y)-g) for x,y,w in cond)
        for e,coef in enumerate((3,-5)):
            avg=sum(p(o,e,x)*x for x in (-1,1))
            for x in (-1,1):
                g_e=sum(p(o,1-e,y)*(G(o,x,y) if e==0 else G(o,y,x)) for y in (-1,1))
                anova+=pO[o]*p(o,e,x)*(g_e-g)*coef*(x-avg)
    assert cov==outer+inner and inner==anova
    checks+=2

# Positive transfer with an independent, arbitrarily concentrated angular
# factor. Exact original SY1 filter polynomial for the retained spin.
q=F(1,2)
for m in range(4,36):
    lam=1-F(1,m)
    T=(( (1+lam)/2, (1-lam)/2),((1-lam)/2,(1+lam)/2))
    assert all(t>0 for row in T for t in row)
    for k in (1,2,3):
        for r in (k,k+1,m,3*m):
            coeff_a={0:1+q,-k:-1,k:-q}
            coeff_b={r:1,r+k:-(1+q),r+2*k:q}
            Q=sum(a*b*lam**abs(t-u) for t,a in coeff_a.items() for u,b in coeff_b.items())
            z=lam**k
            assert Q==lam**(r-k)*(1-z)**2*(z-q)*(1-q*z)
            checks+=1
    D=lam**m*(1-lam);E=lam**(m-1)*(1-lam)**3
    assert E/D==F(1,m*(m-1))
    checks+=1
    # k=1 derivative of log Q w.r.t. lambda, d lambda/ds > 0.
    derivative=lambda r:(r-1)/lam-2/(1-lam)+1/(lam-q)-q/(1-q*lam)
    assert derivative(m)<0<derivative(3*m)
    checks+=1
print(f'{checks} exact rational assertions passed')
