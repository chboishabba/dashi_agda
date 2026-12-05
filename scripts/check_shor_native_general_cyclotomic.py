#!/usr/bin/env python3
"""Independent exact replay of the source-written native monic reduction."""
from fractions import Fraction as F
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly


def trim(a):
    while a and a[0] == 0:
        a = a[1:]
    return a


def rational_op(op,x,y,observe=None):
    if op=='add':z=x+y
    elif op=='sub':z=x-y
    elif op=='mul':z=x*y
    elif op=='div':z=F(x)/F(y)
    elif op=='pow':
        if type(y) is not int or y<0:raise ValueError("nonnegative integer power")
        z=F(x)**y
    else:raise ValueError("unknown rational operation")
    if observe is not None:observe(op,F(x),F(y),F(z))
    return z


def add(a, b, observe=None):
    return trim([rational_op('add',x,y,observe) for x,y in zip([F(0)]*max(0,len(b)-len(a))+a,
                                    [F(0)]*max(0,len(a)-len(b))+b)])


def scale(a, k, observe=None):
    return [rational_op('mul',k,x,observe) for x in a]


def mul(a, b, observe=None):
    if not a:
        return []
    return add(scale(b,a[0],observe)+[F(0)]*(len(a)-1),mul(a[1:],b,observe),observe)


def divide(p, a, observe=None):
    p, r, q = trim(p), trim(a), []
    if not p or p[0] != 1:
        return None
    for _ in range(len(a)+1):
        if not r or len(r)<len(p):
            return q,r
        k = len(r)-len(p)
        q = add(q,[r[0]]+[F(0)]*k,observe)
        r = add(r,scale(p,-r[0],observe)+[F(0)]*k,observe)
    return None


def build(n,observe=None):
    table = {}
    for k in range(1,n+1):
        p = [F(1)]+[F(0)]*(k-1)+[F(-1)]
        for d in reversed(table):
            if k%d==0:
                q,r = divide(table[d],p,observe)
                assert not r
                p=q
        table[k]=p
    return table


def main():
    x=Symbol('x'); rng=Random(46); checks=0
    table=build(40)
    for n,p in table.items():
        oracle=Poly(cyclotomic_poly(n,x),x,domain=QQ)
        assert p==[F(c) for c in oracle.all_coeffs()]
        checks+=1
        for _ in range(12):
            a=[F(rng.randrange(-4,5),rng.randrange(1,5)) for _ in range(2*len(p))]
            b=[F(rng.randrange(-4,5),rng.randrange(1,5)) for _ in range(len(p))]
            q,r=divide(p,a)
            assert add(mul(p,q),r)==trim(a)
            assert len(r)<len(p)
            assert r==trim([F(c) for c in Poly.from_list(a,x,domain=QQ).rem(oracle).all_coeffs()])
            _,r2=divide(p,mul(a,b))
            assert r2==trim([F(c) for c in (Poly.from_list(a,x,domain=QQ)*Poly.from_list(b,x,domain=QQ)).rem(oracle).all_coeffs()])
            checks+=4
    print(f'PASS {checks} exact assertions across 40 cyclotomic orders')


if __name__=='__main__':
    main()
