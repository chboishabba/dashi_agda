#!/usr/bin/env python3
"""Exact cyclic replica cumulant and Wilson plaquette controls; not a gap proof."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
import sympy as S


def partitions(xs):
    if not xs:
        yield ()
        return
    x, *ys = xs
    for p in partitions(ys):
        yield ((x,),) + p
        for j in range(len(p)):
            yield p[:j] + ((x,) + p[j],) + p[j+1:]


def cyclic_zero(a, n):
    t = S.Symbol('t')
    return S.rem(sum(S.Rational(v)*t**i for i,v in enumerate(a)), S.cyclotomic_poly(n,t), t) == 0


def qmul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k, w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i, w*k+x*j-y*i+z*v)


def run():
    checks=0
    for n in range(2,7):
        # One actual joint Bernoulli law, n independent replicas, distinct marks.
        for prob in (Q(1,3),Q(2,5)):
            F=lambda i,x: (i+1)*x-i*i
            def mom(B):
                return sum(w*S.prod(F(i,x) for i in B) for x,w in enumerate((1-prob,prob)))
            kap=sum((-1)**(len(p)-1)*factorial(len(p)-1)*S.prod(mom(B) for B in p) for p in partitions(list(range(n))))
            poly=[Q(0)]*n
            for xs in product(range(2),repeat=n):
                a=[Q(1)]+[Q(0)]*(n-1)
                for i in range(n):
                    a=[sum(a[(k-j)%n]*F(i,xs[j]) for j in range(n)) for k in range(n)]
                w=S.prod(prob if x else 1-prob for x in xs)
                poly=[p+w*v for p,v in zip(poly,a)]
            poly[0]-=n*kap
            assert cyclic_zero(poly,n);checks+=1
        # Affine annihilator rule, including composite cyclic moduli.
        X=list(product(range(n),repeat=3)); rows=[(1,-1,0),(0,2,-2),(1,0,-1)]
        for k in range(4):
            M=rows[:k]; dot=lambda t,x:sum(a*b for a,b in zip(t,x))%n
            sol=[x for x in X if all(dot(t,x)==dot(t,(1,0,2)) for t in M)]
            span={tuple(sum(c*t[i] for c,t in zip(cs,M))%n for i in range(3)) for cs in product(range(n),repeat=k)}
            for u in X:
                a=[sum(dot(u,x)==j for x in sol) for j in range(n)]
                if u in span:a[dot(u,sol[0])]-=len(sol)
                assert cyclic_zero(a,n);checks+=1
            assert len(span)*len(sol)==n**3;checks+=1
    # Literal noncommuting SU(2) plaquette: unit quaternions, reversed legs inverted.
    I=(1,0,0,0); A=(0,1,0,0); B=(0,0,1,0); C=(0,0,0,1)
    triples=[(I,A,B),(B,C,I),(C,A,I),(A,B,C)]
    inv=lambda a:(a[0],-a[1],-a[2],-a[3])
    X=list(product(range(3),repeat=4)); score={}
    for x in X:
        z=0
        for j in range(3):
            a,b,c,d=[triples[i][(j+x[i])%3] for i in range(4)]
            z+=qmul(qmul(qmul(a,b),inv(c)),inv(d))[0]
        score[x]=z
        assert -3<=z<=3;checks+=1
    # Exact Fourier support: only zero-sum frequencies, including no single-leg terms.
    coeff={}
    for u in X:
        a=[sum(score[x] for x in X if (-sum(v*w for v,w in zip(u,x)))%3==j) for j in range(3)]
        coeff[u]=a
        if sum(u)%3:assert cyclic_zero(a,3);checks+=1
    assert any(sum(v!=0 for v in u)==3 and not cyclic_zero(a,3) for u,a in coeff.items());checks+=1
    for x in X:
        a=[Q(0)]*3
        for u,c in coeff.items():
            k=sum(v*w for v,w in zip(u,x))%3
            for j,v in enumerate(c):a[(j+k)%3]+=v
        a[0]-=81*score[x]
        assert cyclic_zero(a,3);checks+=1
        assert score[x]==score[tuple((v+1)%3 for v in x)];checks+=1
    print(f'{checks} exact assertions PASS')


if __name__=='__main__':run()
