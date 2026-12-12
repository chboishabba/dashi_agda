"""Exact Fourier-polynomial tests of fixed vs moving contact subtraction.
Formal Taylor coefficients on a two-torus; not a Wilson integral or L5.
D_x=z d/dz, D_y=w d/dw; physical derivatives are i D_x,i D_y.
"""
from random import Random


def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def mul(p, q):
    out = {}
    for (a,b), v in p.items():
        for (c,d), u in q.items():
            k = (a+c,b+d)
            out[k] = out.get(k, 0) + v*u
    return {k: v for k, v in out.items() if v}


def scale(p, a):
    return {k: a*v for k,v in p.items() if a*v}


def D(p, i):
    return {k: k[i]*v for k,v in p.items() if k[i]*v}


def integral(p):
    return p.get((0,0), 0)


def real_poly(rng, positive=False):
    p = {}
    for k in [(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2)]:
        v = rng.randint(-3,3)
        p[k] = p[(-k[0],-k[1])] = v
    p[(0,0)] = 1+sum(abs(v) for v in p.values()) if positive else rng.randint(-3,3)
    return p


rng = Random(50)
coefficients = slopes = moving = 0
for _ in range(64):
    W, A = real_poly(rng, True), real_poly(rng)
    Ax, Ay = D(A,0), D(A,1)
    Axy = D(Ax,1)
    # Physical h=partial_x partial_y A = -D_x D_y A.
    h = scale(Axy,-1)
    Wh = mul(W,h)
    # W_beta q_beta = partial_x partial_y (W_beta h).
    frozen = scale(D(D(Wh,0),1),-1)
    powers = [{(0,0):1}]
    for k in range(1,7):
        powers.append(mul(powers[-1],A))
    for k in range(7):
        # k! times [t^k] integral W_beta exp(-t A) q_beta.
        lhs = (-1)**k * integral(mul(powers[k],frozen))
        # -t h partial_x partial_y A + t^2 h partial_x A partial_y A.
        rhs = 0
        if k >= 1:
            rhs += k*(-1)**(k-1)*integral(mul(powers[k-1],mul(Wh,Axy)))
        if k >= 2:
            rhs -= k*(k-1)*(-1)**(k-2)*integral(mul(powers[k-2],mul(Wh,mul(Ax,Ay))))
        assert lhs == rhs
        coefficients += 1
        # Moving weighted mixed adjoint: W_s q_s = partial_x partial_y (W_s h).
        assert integral(D(D(mul(powers[k],Wh),0),1)) == 0
        moving += 1
    assert integral(frozen) == 0
    assert integral(mul(A,frozen)) == integral(mul(W,mul(h,h))) > 0
    slopes += 1
print(f'PASS: {coefficients} frozen Taylor coefficients, {moving} moving contact coefficients, {slopes} positive endpoint slopes; exact integer Fourier algebra')
