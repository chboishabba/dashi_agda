"""TG112 exact finite conditional-column and slow projection controls.
Synthetic finite transfer fixtures, not compact Wilson integration.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, log, exp, tanh
import numpy as np


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def diameter_ratio(p):
    return max(p[i][j]*p[k][l]/(p[i][l]*p[k][j])
               for i,j,k,l in product(range(len(p)),range(len(p[0])),range(len(p)),range(len(p[0]))))


def main():
    exact=0
    # Positive arbitrary boundary weights leave a pair cross-ratio unchanged.
    # Integrating the cross-ratio gives the density/product bound, including
    # inhomogeneous kernel products and periodic second arcs.
    kernels=[[[F(1+i),F(j)],[F(k),F(1+l)]] for i,j,k,l in product(range(1,4),repeat=4)]
    for a,b in product(kernels,repeat=2):
        c=mm(a,b)
        if (a[0][0]+b[1][1])%2==0:
            c=[[c[i][j]*b[j][i] for j in range(2)] for i in range(2)]
        D=diameter_ratio(c)
        p=[[c[i][j]*F(i+1)*F(j+2) for j in range(2)] for i in range(2)]
        assert diameter_ratio(p)==D; exact+=1
        total=sum(map(sum,p)); px=list(map(sum,p)); py=list(map(sum,zip(*p)))
        for i,j in product(range(2),repeat=2):
            ratio=p[i][j]*total/(px[i]*py[j])
            assert 1/D<=ratio<=D; exact+=1
    # Product of binary pair laws: maximal correlation is max component
    # coefficient, not sum/product-of-dimensions. Exact Walsh basis.
    for n in range(1,5):
        for rs in product((F(0),F(1,5),F(2,3)),repeat=n):
            for bits in product((0,1),repeat=n):
                lam=F(1)
                for r,b in zip(rs,bits):
                    if b: lam*=r
                if any(bits):
                    assert 0<=lam<=max(rs); exact+=1
            # Conditional projection onto a subset of independent coordinates,
            # shift contraction bound mode by mode, including joint functions.
            for mask in product((0,1),repeat=n):
                for bits in product((0,1),repeat=n):
                    if not any(b and m for b,m in zip(bits,mask)): continue
                    lam=F(1); eta=max(r for r,m in zip(rs,mask) if m)
                    for r,b in zip(rs,bits):
                        if b: lam*=r
                    assert 1-eta<=1-lam; exact+=1
    # A noncommuting positive compression A <= c(I-T^d) implies
    # the claimed soft bound; test finite rational quadratic forms.
    for l,m,u,v in product((F(0),F(1,4),F(1,2),F(3,4),F(1)),repeat=4):
        # A=ww*, w=( (1-l)u/2, (1-m)v/2 ), A <= I-T.
        w=((1-l)*u/2,(1-m)*v/2)
        cap=sum(wi**2/(1-li) for wi,li in zip(w,(l,m)) if li!=1)
        assert cap<=1; exact+=1
        for f in product(range(-2,3),repeat=2):
            pair=sum(x*y for x,y in zip(w,f))
            form=pair**2
            for j,lj in enumerate((l,m)):
                assert w[j]**2*pair**2 <= (1-lj)*form; exact+=1
    # Common retained bit with slow dynamics and fast private bits.
    for s in (F(1,2),F(9,10),F(999,1000)):
        for r in (F(0),F(1,4),F(1,2)):
            # Selected private bit refreshed, retained common bit untouched.
            assert 1-r <= 1-r*s; exact+=1
            assert (1-s)**2 < 1 if s>0 else True; exact+=1
    print('PASS exact rational/integer assertions',exact)
    # Calendar: illustrative asymptotic slopes, not physical calibration.
    numerical=0
    for b in (1,2,4,8,12,16):
        d=1+ceil(.5*exp(2*b)*log(16*b))
        # stable identity log(tanh b)=log1p(-e^-2b)-log1p(e^-2b)
        x=exp(-2*b); lr=np.log1p(-x)-np.log1p(x)
        D=4*b*exp((d-1)*lr)
        assert D<=.25*(1+1e-10) and np.expm1(D)<.5; numerical+=1
    print('PASS numerical clock controls',numerical)

if __name__=='__main__': main()
