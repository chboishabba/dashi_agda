"""P.73 finite controls: Gaussian exact-curl symbol, Wick rows and swap overlap.
No full continuous Wilson integration or physical mass-gap test.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import numpy as np


def run():
    n = 0
    def check(b):
        nonlocal n
        assert b
        n += 1
    # Four-dimensional period-4 exact Fourier symbol (normal axis 0).
    s = (F(0), F(1,2), F(1), F(1,2))
    c = (F(1), F(0), F(-1), F(0))
    cov = F(0); diag=F(0)
    for k in product(range(4),repeat=4):
        total=sum(s[i] for i in k); A=s[k[1]]+s[k[2]]
        v=A/total if total else F(0)
        check(0<=v<=1)
        cov+=c[k[0]]*v/256; diag+=v/256
    check(cov>0); check(diag==F(255,512))
    for k in product(range(4),repeat=3):
        A=s[k[0]]+s[k[1]]; B=sum(s[i] for i in k)
        if B:
            a=sum(c[j]*A/(B+s[j]) for j in range(4))/4
            check(a==A*(1/B-1/(B+1))/4)
            check(a>=0)
    # Exact covariance of even degree-four marks on a rational projection.
    for size in (4,6,8,10):
        v=[F(i+1) for i in range(size)]; vv=sum(x*x for x in v)
        P=[[F(i==j)-v[i]*v[j]/vv for j in range(size)] for i in range(size)]
        for i,j in product(range(size),repeat=2):
            check(sum(P[i][k]*P[k][j] for k in range(size))==P[i][j])
        for K in (P, [[(P[i%size][j%size] if i//size==j//size else F(0)) for j in range(2*size)] for i in range(2*size)]):
            m=len(K)
            blocks=[(i,i+1) for i in range(0,size,2)] if m==size else [(i,i+size) for i in range(size)]
            @lru_cache(None)
            def wick(t):
                if not t: return F(1)
                if len(t)%2: return F(0)
                return sum(K[t[0]][t[j]]*wick(t[1:j]+t[j+1:]) for j in range(1,len(t)))
            def poly(i,j):
                return [(F(1),(i,i,j,j)),(-K[i][i],(j,j)),(-K[j][j],(i,i)),(K[i][i]*K[j][j],())]
            def avg(p): return sum(a*wick(tuple(sorted(t))) for a,t in p)
            ps=[poly(*b) for b in blocks]
            for b,p in zip(blocks,ps):
                row=F(0)
                for d,q in zip(blocks,ps):
                    C=avg([(a*c,t+u) for a,t in p for c,u in q])-avg(p)*avg(q)
                    cross=sum(K[i][j]**2 for i in b for j in d)
                    check(abs(C)<=105*cross)
                    row+=abs(C)
                check(row<=210)
            for (i,j),p in zip(blocks,ps): check(avg(p)==2*K[i][j]**2)
    # Exact arbitrary positive two-fragment law. Swaps, TV and weighted bound.
    for a in (F(1,8),F(1,3),F(7,16)):
        p={(0,0):a,(1,1):a,(0,1):F(1,2)-a,(1,0):F(1,2)-a}
        states=list(product(p,p)); rho={z:p[z[0]]*p[z[1]] for z in states}
        def T(z): return ((z[1][0],z[0][1]),(z[0][0],z[1][1]))
        ov=sum(min(w,rho[T(z)]) for z,w in rho.items())
        check(ov==1-sum(abs(w-rho[T(z)]) for z,w in rho.items())/2)
        A={z for z in states if rho[z]>=rho[T(z)]}
        check(ov==sum(rho[z] for z in states if z not in A)+sum(rho[T(z)] for z in A))
        for co in product(range(-1,2),repeat=4):
            def g(z): return F(co[0]+co[1]*z[0][0]+co[2]*z[0][1]+co[3]*z[0][0]*z[0][1])
            D=sum(w*w*rho[T(z)]/(w+rho[T(z)])**2*(g(z)-g(T(z)))**2 for z,w in rho.items())
            cap=2*sum(min(w,rho[T(z)])*g(z)**2 for z,w in rho.items())
            check(D<=cap)
            for M in (F(1,2),F(2)):
                tail=sum(w*g(z)**2 for z,w in rho.items() if abs(g(z))>M)
                check(D<=2*M*M*ov+2*tail)
        # Exact data processing on an involution-compatible retained projection.
        for obs in (lambda z: (z[0][0],z[1][0]),lambda z:(z[0][1],z[1][1]),lambda z: (z[0],z[1])):
            r={}; t={}
            for z,w in rho.items():
                key=obs(z); r[key]=r.get(key,F(0))+w; t[key]=t.get(key,F(0))+rho[T(z)]
            check(sum(min(r[k],t[k]) for k in r)>=ov)
    # Numerical reference integral only: integrate the normal Fourier direction exactly.
    for L in (16,32,64):
        t=np.sin(np.pi*np.arange(L)/L)**2
        A=t[:,None,None]+t[None,:,None]; B=A+t[None,None,:]
        integrand=np.zeros_like(B); mask=B>0
        integrand[mask]=2*np.broadcast_to(A,B.shape)[mask]*((B[mask]+.5)/np.sqrt(B[mask]*(B[mask]+1))-1)
        print(f'normal-neighbor Gaussian reference quadrature L={L}: {integrand.mean():.9f}')
        check(integrand.mean()>0)
    print(f'period-4 exact normal-neighbor covariance: {cov}')
    print(f'{n} controls PASS (including 3 numerical quadrature positivity checks)')

if __name__=='__main__': run()
