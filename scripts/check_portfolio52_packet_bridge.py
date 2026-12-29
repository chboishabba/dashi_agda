"""Exact finite stationary packet/bridge transport, not a Wilson gap proof."""
from fractions import Fraction as F
from itertools import product
from random import Random

X = list(product((-1, 1), repeat=3))
N = len(X)
rng = Random(52)
chars = [[x[0]**(m&1)*x[1]**((m>>1)&1)*x[2]**((m>>2)&1) for x in X] for m in range(N)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))/N

def mul(a,b):
    return [x*y for x,y in zip(a,b)]

def sub(a,b):
    return [x-y for x,y in zip(a,b)]

def apply(a, mult):
    c = [dot(a,h)*t for h,t in zip(chars,mult)]
    return [sum(t*h[i] for t,h in zip(c,chars)) for i in range(N)]

checks = 0
for _ in range(64):
    e = [F(rng.randint(8,19),20) for i in range(3)]
    lam = [e[0]**(m&1)*e[1]**((m>>1)&1)*e[2]**((m>>2)&1) for m in range(N)]
    n = rng.randint(1,4)
    modes = rng.sample(range(1,N),3)
    c = [F(rng.choice([-3,-2,-1,1,2,3])) for m in modes]
    f = [sum(t*chars[m][i] for t,m in zip(c,modes)) for i in range(N)]
    B = [F(rng.randint(-7,7)) for i in X]
    B = [b-sum(B)/N for b in B]
    norm = dot(f,f)
    C = dot(B,mul(f,f))
    endpoint = []
    for k in (n,2*n):
        r = [t**k for t in lam]
        v = apply(f,[1/t for t in r]); w = apply(f,r)
        u = apply(B,[t/(1+t*t) for t in r])
        z = [a-norm for a in mul(v,w)]
        assert apply(v,r)==f
        assert dot(v,w)==norm
        assert sum(u)==0
        def L(g):
            Jg = apply(mul(B,apply(g,r)),r)
            Qg = apply(g,[t*t for t in r])
            return sub(sub(Jg,mul(u,Qg)),apply(mul(u,g),[t*t for t in r]))
        assert L([F(1)]*N)==[0]*N
        E = 2*dot(u,z)
        assert C == E+dot(v,L(v))
        assert E == dot(B,apply(z,[2*t/(1+t*t) for t in r]))
        rho = min(r[m] for m in modes)
        err = 2*(1/rho+rho-2)*norm
        assert sum(map(abs,sub(mul(v,w),mul(f,f))))/N<=err
        assert abs(E-2*dot(u,mul(f,f)))<=2*max(map(abs,u))*err
        endpoint.append((v,L(v),E))
        checks+=8
    # Transport the old connected operator to the doubled bridge.
    v2,L2v2,E2 = endpoint[1]
    v1,L1v1,E1 = endpoint[0]
    T = [t**n for t in lam]
    assert apply(v2,T)==v1
    assert dot(v2,sub(L2v2,apply(L1v1,T)))==E1-E2
    checks+=2
print(f'PASS {checks} exact rational assertions across 64 multi-mode packets and dyadic bridge controls')
