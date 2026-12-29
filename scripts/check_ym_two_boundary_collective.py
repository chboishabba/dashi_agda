"""Finite exact controls for TG96; not a continuous Wilson or L5 test."""
from fractions import Fraction as F
from itertools import product
from random import Random


def main():
    n = 0
    rng = Random(9601)
    # Two-state positive bridge: expansion into a constant cut plus residual.
    # Four time vertices, two spatial strands, a spatial interaction at t=1.
    # The two-copy union graph exchange preserves exact augmented weights.
    for trial in range(32):
        k = [[F(rng.randrange(2, 10)) for _ in range(2)] for _ in range(2)]
        c = min(map(min, k)) / 2
        w = [[F(rng.randrange(0, 5)) for _ in range(2)] for _ in range(2)]
        def weight(x, flags):
            a,b,d = flags
            return (k[x[0]][x[1]]-c if a else c)*(k[x[2]][x[3]]-c if b else c)*(w[x[1]][x[3]] if d else 1)
        xs = list(product(range(2), repeat=4))
        fs = list(product(range(2), repeat=3))
        for x in xs:
            assert sum(weight(x,f) for f in fs)==k[x[0]][x[1]]*k[x[2]][x[3]]*(1+w[x[1]][x[3]])
            n+=1
            assert all(c/k[x[i]][x[i+1]] >= c/max(map(max,k)) for i in (0,2)); n+=1
        # Random exact union graph exchange; disconnected target mark stays fixed.
        for _ in range(100):
            x,y = rng.choice(xs),rng.choice(xs); f,g=rng.choice(fs),rng.choice(fs)
            edges=[(0,1),(2,3),(1,3)]; comp={0}
            for _ in range(4):
                for i,(u,v) in enumerate(edges):
                    if (f[i] or g[i]) and (u in comp or v in comp): comp.update((u,v))
            xx=tuple(y[i] if i in comp else x[i] for i in range(4)); yy=tuple(x[i] if i in comp else y[i] for i in range(4))
            ff=tuple(g[i] if u in comp and v in comp else f[i] for i,(u,v) in enumerate(edges)); gg=tuple(f[i] if u in comp and v in comp else g[i] for i,(u,v) in enumerate(edges))
            assert weight(x,f)*weight(y,g)==weight(xx,ff)*weight(yy,gg); n+=1
            if 3 not in comp:
                assert (x[0]-y[0])*(x[3]-y[3])==-(xx[0]-yy[0])*(xx[3]-yy[3]); n+=1
    # Rational weighted path bound: use t=1+rho^2/2, v=1-rho^2.
    # L=1+2 sum_{r>=1}(vt)^r and D*u*t*L <= 1/2.
    for j in range(2,101):
        rho=F(1,j); v=1-rho*rho; t=1+rho*rho/2
        L=(1+v*t)/(1-v*t); D=64; u=rho*rho/(16*D)
        assert v*t<1 and L<=4/(rho*rho); n+=1
        assert D*u*t*L<=F(1,2); n+=1
        assert 1/(1-D*u*t*L)<=2; n+=1
    # Shared neutral, gapless controls: if spatial/vertical cut probability vanishes
    # too fast, a bounded number of physical blocks does not attenuate the chain.
    for j in range(2,101):
        lam=1-F(1,j*j)
        assert (1-lam)**2/lam<=F(2,j**4); n+=1
        assert lam**j>=1-F(1,j); n+=1
    print(f'{n} exact rational controls PASS')

if __name__ == '__main__': main()
