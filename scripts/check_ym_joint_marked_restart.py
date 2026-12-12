#!/usr/bin/env python3
"""Exact conditional Gaussian marked-jet and partition controls; not Wilson integration."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
import sympy as S

# Labelled set partitions; each label is distinct even for repeated observables.
def parts(xs):
    if not xs:
        yield ()
        return
    x, *ys = xs
    for p in parts(ys):
        yield ((x,),)+p
        for j in range(len(p)):
            yield p[:j]+((x,)+p[j],)+p[j+1:]


def cumulant(ms, inds):
    from math import factorial
    return S.expand(sum((-1)**(len(p)-1)*factorial(len(p)-1)*S.prod(ms(tuple(sorted(b))) for b in p) for p in parts(list(inds))))


def run():
    checks=0
    x,y,q,t,s=S.symbols('x y q t s');z=S.Matrix([x,y])
    for k in range(1,13):
        H=S.Matrix([[k+2,1],[1,k+3]]); G=H.inv(); b=S.Matrix([1,-2]); d=S.Integer(5);a=-G*b
        # Exact fixed-q quadratic conditional: z = a*q + centered Gaussian.
        W=[S.Matrix([[2,1],[1,-1]]),S.Matrix([[1,-1],[-1,3]])]
        l=[S.Matrix([1,2]),S.Matrix([-1,1])]
        m=[S.expand(((z+a*q).T*w*(z+a*q))[0]/2+(v.T*(z+a*q))[0]*q) for w,v in zip(W,l)]
        @lru_cache(None)
        def wick(i,j):
            if i+j==0:return S.Integer(1)
            if (i+j)%2:return S.Integer(0)
            if i:return ((i-1)*G[0,0]*wick(i-2,j) if i>=2 else 0)+(j*G[0,1]*wick(i-1,j-1) if j else 0)
            return (j-1)*G[1,1]*wick(0,j-2)
        def avg(f):
            return S.expand(sum(c*wick(i,j) for (i,j),c in S.Poly(S.expand(f),x,y).terms()))
        for f in [m[0],m[1],m[0]*m[1]]:
            # Differentiate at fixed original z' before completing square.
            raw=S.expand(f.subs({x:x-a[0]*q,y:y-a[1]*q},simultaneous=True))
            direct=S.diff(raw,q).subs({x:x+a[0]*q,y:y+a[1]*q},simultaneous=True)
            score=(b.T*z)[0]
            assert S.expand(S.diff(avg(f),q)-avg(direct)+avg(f*score)-avg(f)*avg(score))==0;checks+=1
        # Joint second cumulant includes all mixed linear and quadratic terms.
        vv=[w*a+v for w,v in zip(W,l)]
        cov=S.expand(avg(m[0]*m[1])-avg(m[0])*avg(m[1])); ref=S.trace(W[0]*G*W[1]*G)/2+q*q*(vv[0].T*G*vv[1])[0]
        assert S.expand(cov-ref)==0;checks+=1
        assert S.expand(S.diff(cov,q,2)-2*(vv[0].T*G*vv[1])[0])==0;checks+=1
        assert S.diff(cov,q,3)==0;checks+=1
        # Source partition differentiation on finite exact probability law.
        weights=[Q(k+i,4*k+6) for i in range(4)]; f=[i*i-2 for i in range(4)]; h=[2*i-1 for i in range(4)]; v=[(-1)**i for i in range(4)]
        vs=[f,h,v]
        def ms(inds):return sum(w*S.prod(vs[j][i] for j in inds) for i,w in enumerate(weights))
        # d/dt covariance under tilt by v equals third cumulant.
        def der(inds):return ms(tuple(inds)+(2,))-ms(inds)*ms((2,))
        assert der((0,1))-der((0,))*ms((1,))-ms((0,))*der((1,))==cumulant(ms,(0,1,2));checks+=1
        # Product moment derivative is the sum of derivatives of cumulants over all partitions.
        vals=[f,h,v, [i+1 for i in range(4)]]
        def mom(inds):return sum(w*S.prod(vals[j][i] for j in inds) for i,w in enumerate(weights))
        for n in (1,2,3):
            labels=tuple(range(n)); tilt=3
            rhs=sum(sum(cumulant(mom,tuple(b)+(tilt,))*S.prod(cumulant(mom,c) for j,c in enumerate(p) if j!=i) for i,b in enumerate(p)) for p in parts(list(labels)))
            assert S.expand(rhs-(mom(labels+(tilt,))-mom(labels)*mom((tilt,))))==0;checks+=1
    print(f'{checks} exact assertions PASS')

if __name__=='__main__':run()
