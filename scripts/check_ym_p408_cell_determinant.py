"""Exact rational controls for periodic marked-cell replica determinant.
Finite positive matrix kernels, not 4D Wilson integration or mass-gap proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def check(seed,m):
    # Positive PSD transfer, distinct marked complete transition blocks.
    v=[[1+(seed+3*i+5*j+i*j)%7 for j in range(3)] for i in range(2)]
    k=mm(v,list(zip(*v)))
    # Marks can depend on both boundary states (conditional mean of whole block).
    f=[[i-2*j+seed%3 for j in range(2)] for i in range(2)]
    d=[[3*i+j-(i+j+seed%2)**2 for j in range(2)] for i in range(2)]
    jg=m-2
    z=trace(prodmat([k]*m)); z2=z*z
    # Exact original single-copy covariance from cyclic paths.
    paths=list(product(range(2),repeat=m))
    def getmark(mark,j,x):return mark[x[j]][x[(j+1)%m]]
    weights={x:prod(k[x[j]][x[(j+1)%m]] for j in range(m)) for x in paths}
    ef=sum(w*getmark(f,0,x) for x,w in weights.items())
    ed=sum(w*getmark(d,jg,x) for x,w in weights.items())
    efd=sum(w*getmark(f,0,x)*getmark(d,jg,x) for x,w in weights.items())
    target=z*efd-ef*ed
    ps=0; ds=0; signed=0; absupper=0; checks=0
    for x in paths:
        for y in paths:
            a=[]; b=[]; markcoeff={}
            for j in range(m):
                jp=(j+1)%m
                p=k[x[j]][x[jp]]*k[y[j]][y[jp]]
                q=k[x[j]][y[jp]]*k[y[j]][x[jp]]
                a.append(Q(p+q,2)); b.append(Q(p-q,2))
                if j in (0,jg):
                    h=f if j==0 else d
                    hp=p*(h[x[j]][x[jp]]-h[y[j]][y[jp]])
                    hq=q*(h[x[j]][y[jp]]-h[y[j]][x[jp]])
                    markcoeff[j]=(Q(hp+hq,2),Q(hp-hq,2)) # left/right
                    bound=max(abs(z) for row in h for z in row)
                    assert all(abs(z)<=2*bound*a[j] for z in markcoeff[j]); checks+=1
            u=range(1,jg); w=range(jg+1,m)
            fl,fr=markcoeff[0]; gl,gr=markcoeff[jg]
            forward=fr*gl*prod(b[j] for j in u)*prod(a[j] for j in w)
            reverse=fl*gr*prod(a[j] for j in u)*prod(b[j] for j in w)
            signed+=forward+reverse
            absupper+=abs(forward)+abs(reverse)
            ps+=prod(a); ds+=prod(b)
            if seed==1: # independent literal swap-orbit enumeration
                part=0; obs=0
                for e in product(range(2),repeat=m):
                    xx=tuple(y[j] if e[j] else x[j] for j in range(m)); yy=tuple(x[j] if e[j] else y[j] for j in range(m))
                    wgt=weights[xx]*weights[yy]
                    part+=wgt
                    obs+=wgt*(getmark(f,0,xx)-getmark(f,0,yy))*(getmark(d,jg,xx)-getmark(d,jg,yy))
                assert Q(part,2**m)==prod(a)+prod(b)
                assert Q(obs,2**m)==forward+reverse
                checks+=2
    assert ps+ds==z2
    assert ps-ds==trace(prodmat([k]*(2*m)))
    assert 0<=ds<=ps<=z2
    assert signed==2*target
    assert abs(signed)<=absupper
    return checks+5


def prodmat(mats):
    out=mats[0]
    for k in mats[1:]:out=mm(out,k)
    return out


if __name__=='__main__':
    n=sum(check(seed,m) for seed in range(1,9) for m in (4,5,6))
    print(f'{n} exact rational assertions PASS')
