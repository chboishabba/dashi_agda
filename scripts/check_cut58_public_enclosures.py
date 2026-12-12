#!/usr/bin/env python3
"""Independent public numerical and normalization controls, not kernel execution."""
from fractions import Fraction as F
from math import factorial
from random import Random
import mpmath as mp


def pi_ball(k):
    return 4*sum((F((-1)**j, 2*j+1) for j in range(2*k)), F(0)), F(4,4*k+1)


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def taylor(t,m):
    p = (F(1), F(0))
    x,y = F(0), F(0)
    for j in range(m):
        x,y = x+p[0]/factorial(j),y+p[1]/factorial(j)
        p = mul(p,(F(0),t))
    return x,y


def root_box(n,k,m):
    if not n:
        return None
    c,e = pi_ball(k)
    t,r = 2*c/n,2*e/n
    if abs(t)/(m+1)>F(1,2):
        return None
    return taylor(t,m),r+2*abs(t)**m/factorial(m)


def mpq(x):
    return mp.mpf(x.numerator)/x.denominator


def main():
    mp.mp.dps=90
    checks=exact=smoke=0
    for k in (0,1,2,4,8,16,32,64,128):
        c,r=pi_ball(k)
        d,s=pi_ball(k+1)
        assert c<=d<=d+s<=c+r
        assert r==F(4,4*k+1)
        checks+=2
        assert mpq(c)<=mp.pi<=mpq(c+r)
        smoke+=1
        for n in (1,2,3,4,5,7,8,12,17,31):
            for m in (0,4,16,32):
                box=root_box(n,k,m)
                if box is None:
                    assert abs(2*c/n)/(m+1)>F(1,2)
                    checks+=1
                    continue
                (x,y),e=box
                assert e>=0
                checks+=1
                known={1:(1,0),2:(-1,0),4:(0,1)}
                if n in known:
                    u,v=known[n]
                    assert abs(x-u)<=e and abs(y-v)<=e
                    checks+=1
                    exact+=1
                z=mp.exp(2j*mp.pi/n)
                assert abs(mpq(x)-z.real)<=mpq(e) and abs(mpq(y)-z.imag)<=mpq(e)
                smoke+=1
    rng=Random(58)
    for _ in range(400):
        a,b,c,d=(F(rng.randrange(-9,10),rng.randrange(1,10)) for _ in range(4))
        alpha=F(rng.randrange(1,8),8)
        assert (a+alpha*b)*(c+alpha*d)==a*c+alpha**2*b*d+alpha*(a*d+b*c)
        assert (-alpha*b)+alpha*b==0
        assert ((a+alpha*b)==(c+alpha*d))==((a-c)==-alpha*(b-d))
        checks+=3
    print(f'PASS {checks} exact assertions; {exact} exact known-root boxes; {smoke} high-precision smoke checks; 400 split-kernel fixtures')


if __name__=='__main__':
    main()
