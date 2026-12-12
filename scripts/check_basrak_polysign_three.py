"""Exact independent arithmetic tests for the source-specific chart."""
from fractions import Fraction as Q
from itertools import product


def chart(x):
    a,b,c=x
    return a-c,b-c


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c-b*d


def conv(x,y):
    return tuple(sum(x[i]*y[(k-i)%3] for i in range(3)) for k in range(3))


def ray(i,m):
    return ((m,0),(0,m),(-m,-m))[i]


def coarse(x):
    a,b=x
    t=(a,b,0)
    _,m,h=sorted(t)
    return ray(t.index(h),h-m)


def spider(i,a,j,b):
    if i==j:
        return ray(i,a+b)
    return ray(i,a-b) if b<=a else ray(j,b-a)


T=list(product(range(-2,3),repeat=3))
for x,y in product(T,repeat=2):
    assert chart(add(x,y))==add(chart(x),chart(y))
    assert chart(conv(x,y))==mul(chart(x),chart(y))
for x,t in product(T,range(-5,6)):
    assert chart(tuple(a+t for a in x))==chart(x)
M=[Q(i,3) for i in range(13)]
for i,j,a,b in product(range(3),range(3),M,M):
    x,y=ray(i,a),ray(j,b)
    assert coarse(add(x,y))==spider(i,a,j,b)
    assert mul(x,y)==ray((i+j)%3,a*b)
for a,b in product([Q(i,7) for i in range(-20,21)],repeat=2):
    u,v=coarse((a,b)),coarse((-a,-b))
    assert tuple(x-y for x,y in zip(u,v))==(a,b)
print('PASS 15625 triple addition/product pairs, 1375 common shifts, 1521 source ray pairs, 1681 rational antipodal identities')
