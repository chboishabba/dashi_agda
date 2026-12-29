"""TG101. Exact posterior, Cauchy Gram and padded determinant checks."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import sympy as sp

def main():
    rng=Random(10117)
    n=0
    for trial in range(80):
        # Conditional laws q_r, relative to counting measure, with a uniform
        # marginal on u by cyclic translation. The marks need not be local.
        m=3+trial%4
        base=[rng.randint(1,40)**2 for _ in range(m)]
        q=[[Q(base[(u-r)%m],sum(base)) for u in range(m)] for r in range(m)]
        f=[[rng.randint(-9,9) for u in range(m)] for r in range(m)]
        for u,v in product(range(m),repeat=2):
            a=b=c=Q(0)
            overlap=sum(min(row[u],row[v]) for row in q)
            floor=Q(0)
            for r in range(m):
                x=f[r][u]-f[r][v]
                floor+=min(q[r][u],q[r][v])*overlap*x*x/2
                for s in range(m):
                    y=f[s][u]-f[s][v]
                    h=q[r][u]*q[s][v]
                    k=q[r][v]*q[s][u]
                    w=h*k/(h+k)
                    a+=w*x*x
                    b+=w*x*y
                    c+=w*(x+y)**2/2
                    assert w==q[r][u]*q[s][u]/(q[r][u]/q[r][v]+q[s][u]/q[s][v])
                    n+=1
            assert c==a+b and floor<=a<=c<=2*a
            n+=1
    print(n,'posterior checks PASS',flush=True)
    for trial in range(35):
        # K is positive definite with positive entries. Construct actual
        # length-six reflected half kernels at five placements.
        B=sp.Matrix(4,4,lambda i,j:rng.randint(1,5))
        K=B*B.T+sp.eye(4)
        H=sp.diag(*[rng.randint(-4,4) for _ in range(4)])
        M=[K**(1+i)*H*K**(5-i) for i in range(5)]
        k=K**6
        for p in [M[0]-2*M[2]+M[4], M[1]-M[3]]:
            for y,rest in product(range(4),range(2)):
                i,j=2*rest,2*rest+1
                a,b=k[i,y],k[j,y]
                c,d=p[i,y],p[j,y]
                den=a*a+b*b
                assert c*c+d*d-(a*c+b*d)**2/den==(a*d-b*c)**2/den
                assert a*a*b*b*(c/a-d/b)**2==(a*d-b*c)**2
                n+=2
    print(n,'including padded minors PASS',flush=True)
    # A gauge-covariant toy narrow channel. Haar swap cost tends to zero
    # even with constant conditional variance. Positive floors tested above.
    for m in (4,8,16,32,64):
        q=[[Q(int((u-r)%m in (0,1)),2) for u in range(m)] for r in range(m)]
        f=lambda r,u: 1 if r==u else -1
        cost=Q(0)
        for r in range(m):
            for u,v in product([r,(r+1)%m],repeat=2):
                for s in (v,(v-1)%m):
                    if q[r][v] and q[s][u]:
                        cost+=Q((f(r,u)-f(r,v)+f(s,u)-f(s,v))**2,16*m*m)
        assert cost==Q(2,m)
        n+=1
    x,y,z=sp.symbols('x y z')
    # Temporal reweighting with reflected return and changing suffix.
    for trial in range(200):
        z=range(4)
        a=[Q(rng.randint(1,10)) for _ in z]
        h=[Q(rng.randint(1,8),5) for _ in z]
        f=[[Q(rng.randint(-8,8)) for _ in range(2)] for _ in z]
        L=[[Q(rng.randint(1,9),4) for _ in range(2)] for _ in z]
        t=[sum(row)/2 for row in f]
        m=[sum(row)/2 for row in L]
        p=[sum(x*y for x,y in zip(row,l))/2 for row,l in zip(f,L)]
        u=[x/y for x,y in zip(p,m)]
        b=[a[i]*h[i]*m[i] for i in z]
        Z=sum(x*x for x in a)
        W=sum(x*x for x in b)
        old=sum(x*x*y for x,y in zip(a,t))/Z
        new=sum(x*x*y for x,y in zip(b,u))/W
        direct=sum(a[i]**2*h[i]**2*m[i]*(p[i]-m[i]*t[i]) for i in z)
        suffix=sum(b[i]**2*(t[i]-old) for i in z)
        assert new-old==(direct+suffix)/W
        n+=1
    assert sp.factor((x+y)**2+(x-y)**2-2*(x*x+y*y))==0
    print(n+1,'total exact checks PASS')
if __name__=='__main__':
    main()
