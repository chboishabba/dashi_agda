"""Exact strong-score shape algebra; no Wilson equilibrium or mass-gap claim."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
import sympy as S


def run():
    checks = 0

    def ck(condition):
        nonlocal checks
        assert condition, checks
        checks += 1

    s, b, A, C, T = S.symbols('s b A C T', positive=True)
    B = 4*s+2*b
    D = s*s*A+s*b*C+b*b*T
    z = 1-D/B**2
    ck(S.simplify(s*S.diff(z,s)+b*S.diff(z,b)) == 0)
    ck(S.simplify((S.diff(D,s)-8*D/B).subs(s,b)-b*(2*A-C-4*T)/3) == 0)
    ck(S.simplify(S.diff(z,s)+(S.diff(D,s)-8*D/B)/B**2) == 0)
    ck(S.simplify(S.diff(D,s)*s+S.diff(D,b)*b-2*D) == 0)
    # Pair coefficient cancellation, including six distinct staples and all 15 overlaps.
    pairs = list(combinations(range(6),2))
    coeff = lambda i,j,t: -4 if i//2==t and j//2==t else -1 if (i//2==t)!=(j//2==t) else 2
    for i,j in pairs:
        ck(sum(coeff(i,j,t) for t in range(3)) == 0)
    rng = Random(408)
    dot = lambda x,y: sum(a*b for a,b in zip(x,y))
    def unit(v):
        d=1+dot(v,v)
        return ((1-dot(v,v))/d, *(2*x/d for x in v))
    ident=(F(1),F(0),F(0),F(0))
    signs=set()
    for v in [F(1,100),F(1,20),F(1,5)]:
        p,m=unit([v,F(0),F(0)]),unit([-v,F(0),F(0)])
        for idx in [0,2]:
            vs=[ident]*6; vs[idx]=p; vs[idx+1]=m
            d={(i,j):2-2*dot(vs[i],vs[j]) for i,j in pairs}
            signed=sum(coeff(i,j,0)*d[i,j] for i,j in pairs)
            ck(signed!=0); signs.add(signed>0)
    ck(signs=={True,False})
    for _ in range(512):
        vs=[unit([F(rng.randrange(-8,9),17) for _ in range(3)]) for _ in range(6)]
        ss,bb=F(rng.randrange(1,13)),F(rng.randrange(1,13))
        weights=[ss]*4+[bb]*2; B0=sum(weights)
        r=tuple(sum(c*v[k] for c,v in zip(weights,vs)) for k in range(4))
        w=tuple(sum(v[k] for v in vs[:4]) for k in range(4))
        u=tuple(sum(v[k] for v in vs[4:]) for k in range(4))
        ds={(i,j):2-2*dot(vs[i],vs[j]) for i,j in pairs}
        t2=dot(r,r); dd=sum(weights[i]*weights[j]*ds[i,j] for i,j in pairs)
        ck(B0*B0-t2==dd)
        ck(all(dot(v,v)==1 for v in vs))
        c=tuple(x-4*y/B0 for x,y in zip(w,r))
        c2=tuple(2*bb*(x-2*y)/B0 for x,y in zip(w,u))
        ck(c==c2)
        ck(tuple(ss*x+bb*y for x,y in zip(w,u))==r)
        ck(dot(c,r)==dot(w,r)-4*t2/B0)
        if t2:
            # d_s log(t/B) via vector and via all 15 pair overlaps.
            d_s=sum(((weights[j] if i<4 else 0)+(weights[i] if j<4 else 0))*ds[i,j] for i,j in pairs)
            ck(dot(w,r)/t2-4/B0==-(d_s-8*dd/B0)/(2*t2))
            ck(ss*(dot(w,r)/t2-4/B0)+bb*(dot(u,r)/t2-2/B0)==0)
        b0=F(7); r0=tuple(b0*sum(v[k] for v in vs) for k in range(4)); tt=dot(r0,r0)
        leading=[]
        for axis in range(3):
            ww=tuple(sum(v[k] for i,v in enumerate(vs) if i//2!=axis) for k in range(4))
            signed=sum(coeff(i,j,axis)*ds[i,j] for i,j in pairs)
            if tt:
                lead=-F(3,2)*(dot(ww,r0)/tt-4/(6*b0))
                ck(lead==b0*signed/(4*tt)); leading.append(lead)
        ck(sum(leading)==0)
    # Coherent signed observable: a traceless shape response cancels on the invariant part,
    # but a direction-sensitive observable need not cancel. Exact finite symmetry control.
    for _ in range(128):
        q=[F(rng.randrange(-20,21),7) for _ in range(3)]
        qbar=sum(q)/3; tr=[x-qbar for x in q]
        W=[F(rng.randrange(-20,21),11) for _ in range(3)]; Wbar=sum(W)/3
        ck(sum(tr)==0)
        ck(sum(x*y for x,y in zip(W,tr))==sum((x-Wbar)*y for x,y in zip(W,tr)))
        ck(sum(Wbar*y for y in tr)==0)
    ck(sum(x*y for x,y in zip([1,0,0],[2,-1,-1]))==2)
    print(f'PASS: {checks} exact symbolic/rational assertions')


if __name__=='__main__':
    run()
