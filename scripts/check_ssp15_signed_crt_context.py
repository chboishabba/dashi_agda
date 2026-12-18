"""Independent arithmetic referee; no new FRACDASHI execution semantics.
Conway FRACTRAN, classical CRT/localization; JMD byte fixture; DASHI residual weld.
"""
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

P = (2,3,5,7,11,13,17,19,23,29,31,41,47,59,71)
K = (46,20,9,6,2,3,1,1,1,1,1,1,1,1,1)


def local(v, i):
    p,k = P[i],K[i]
    q = p**k
    return v[i],prod(pow(r,e,q) for j,(r,e) in enumerate(zip(P,v)) if j!=i)%q


def rational(v):
    return Fraction(prod(p**e for p,e in zip(P,v) if e>=0),
                    prod(p**(-e) for p,e in zip(P,v) if e<0))


def oracle(x,p,k):
    a,b = x.numerator,x.denominator
    e = 0
    while a%p==0:
        a//=p
        e+=1
    while b%p==0:
        b//=p
        e-=1
    q=p**k
    return e,a*pow(b,-1,q)%q


def observe(e,u,p,k,d=0):
    t=e+d
    return None if t<0 else pow(p,t,p**k)*u%(p**k)


def key(e,u,p,k,h):
    if e < -h:
        return ('blocked',)
    if e >= k+h:
        return ('zero',)
    return ('live',e,u%p**(k-max(0,e-h)))


def advance_key(a,p,k,h,d,multiplier):
    assert h>0 and abs(d)<=1 and multiplier%p
    if a[0]!='live':
        return a
    _,e,u=a
    return key(e+d,u*multiplier,p,k,h-1)


def main():
    rng=Random(369)
    local_checks=updates=quotient_states=classes=transitions=0
    for _ in range(512):
        v=[rng.randrange(-12,13) for _ in P]
        delta=[rng.randrange(-4,5) for _ in P]
        w=[a+b for a,b in zip(v,delta)]
        x,y=rational(v),rational(w)
        for i,(p,k) in enumerate(zip(P,K)):
            e,u=local(v,i)
            assert (e,u)==oracle(x,p,k)
            assert local(w,i)==oracle(y,p,k)
            q=p**k
            assert local(w,i)==(e+delta[i],u*prod(pow(r,d,q) for j,(r,d) in enumerate(zip(P,delta)) if j!=i)%q)
            local_checks+=2
            updates+=1
    for p,k in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(5,2),(7,1)):
        for h in range(5):
            forward,reverse={},{}
            for e,u in product(range(-h-3,k+h+4),range(1,p**k)):
                if u%p==0:
                    continue
                a=key(e,u,p,k,h)
                b=tuple(observe(e,u,p,k,d) for d in range(-h,h+1))
                assert forward.setdefault(a,b)==b
                assert reverse.setdefault(b,a)==a
                quotient_states+=1
                if h:
                    for d,m in product((-1,0,1),range(1,p**k)):
                        if m%p:
                            assert advance_key(a,p,k,h,d,m)==key(e+d,u*m,p,k,h-1)
                            transitions+=1
            assert len(forward)==1+(2*h+1)*(p**k-p**(k-1))+p**(k-1)
            classes+=len(forward)
    # Canonical virtual 53 is an additive presentation, not the prime product.
    v=[0]*15;v[P.index(59)]=1;v[P.index(7)]=-1
    assert rational(v)==Fraction(59,7) and rational(v)!=53
    assert local(v,P.index(7))==(-1,59%7**6)
    assert observe(-1,59,7,6) is None
    # Coarse residue alone fails even with same signed valuation.
    assert observe(3,1,3,2)==observe(3,2,3,2)==0
    assert observe(3,1,3,2,-3)!=observe(3,2,3,2,-3)
    # Huge signed exponents without rational materialization; local unit law.
    v=[(-1)**i*(2**1024+i) for i in range(15)]
    for i,(p,k) in enumerate(zip(P,K)):
        e,u=local(v,i);q=p**k;phi=q-q//p
        assert e==v[i] and u==prod(pow(r,v[j]%phi,q) for j,r in enumerate(P) if j!=i)%q
    print(f'local={local_checks} updates={updates} quotient_states={quotient_states} classes={classes} transitions={transitions} huge_lanes=15')

if __name__=='__main__':
    main()
