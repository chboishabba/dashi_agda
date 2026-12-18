#!/usr/bin/env python3
"""Exact finite comparators for weighted white convexity and mask release.
Not continuous Wilson integration or a proof of the analytical bounds.
"""
from fractions import Fraction as F
from itertools import product, permutations


def run():
    count = 0
    # Square roots of exponentially localized weights are rational here.
    for n in (4, 6, 8):
        for root in range(n):
            d = [min((i-root)%n, (root-i)%n) for i in range(n)]
            r = [F(1, 2**j) for j in d]; w = [x*x for x in r]
            H = [[F(4 if i==j else -1 if (i-j)%n in (1,n-1) else 0)
                  for j in range(n)] for i in range(n)]
            C = [[r[i]*H[i][j]/r[j] for j in range(n)] for i in range(n)]
            # Symmetrized conjugation is uniformly coercive by row sums.
            for i in range(n):
                assert C[i][i]-sum(abs((C[i][j]+C[j][i])/2) for j in range(n) if j!=i)>=1; count+=1
            assert sum(w)<=F(5,3); count+=1
            for z in (product((-1,0,1), repeat=n) if n==4 else (tuple((i+j)%3-1 for i in range(n)) for j in range(3*n))):
                s = sum(wi*zi*zi for wi,zi in zip(w,z))
                drift = sum(w[i]*z[i]*sum(H[i][j]*z[j] for j in range(n)) for i in range(n))
                assert drift>=s; count+=1
                # Boundary flux of weighted radial field on a product interval.
                assert all(w[i]*z[i]*z[i]>=0 for i in range(n) if abs(z[i])==1); count+=1
                assert sum(wi*wi*zi*zi for wi,zi in zip(w,z))<=s; count+=1
    # Union of several localized weights: each target has a uniform floor,
    # total weight linear in number of roots, maximal weight <= 1.
    for n in (4,6,8,12):
        for mask in range(1,1<<min(n,8)):
            roots=[i for i in range(min(n,8)) if mask>>i&1]
            w=[F(3,5)*sum(F(1,4**min((i-j)%n,(j-i)%n)) for j in roots) for i in range(n)]
            assert max(w)<=1; count+=1
            assert sum(w)<=len(roots); count+=1
            assert all(w[i]>=F(3,5) for i in roots); count+=1
    # Frozen-exterior forcing in a localized weighted norm. The source
    # field here is a finite tridiagonal comparator, not a Wilson saddle.
    for n in (6,8,10):
        for root in range(n):
            w=[F(1,4**min((i-root)%n,(root-i)%n)) for i in range(n)]
            for R in (1,2):
                interior={i for i in range(n) if min((i-root)%n,(root-i)%n)<R}
                exterior=set(range(n))-interior
                for sign in (-1,1):
                    y=[F(sign*(i%3+1)) if i in exterior else F(0) for i in range(n)]
                    b=[-y[(i-1)%n]-y[(i+1)%n] for i in range(n)]
                    assert sum(w[i]*b[i]**2 for i in interior)<=16*sum(w[j]*y[j]**2 for j in exterior); count+=1
                    assert sum(w[j] for j in exterior)<=F(8,3*4**R); count+=1
    # Exact exponential-moment algebra constants: weighted radial drift
    # remains coercive after adding a linear forcing, by Young's inequality.
    for w in (F(1),F(1,4),F(1,16)):
        for x,b in product(range(-4,5),repeat=2):
            assert w*(x*x+x*b)>=w*(x*x/ F(2)-b*b/F(2)); count+=1
    # Exact nonproduct finite conditional law: release hard masks in any order.
    # The fixture is deliberately not an independent measure.
    n=4; states=list(product((-2,-1,0,1,2),repeat=n))
    masses={x:F(1+sum((x[i]-x[(i+1)%n])**2 for i in range(n)),
                20**sum(abs(v)==2 for v in x)) for x in states}
    def selected(mask): return {x:w for x,w in masses.items() if all(abs(x[i])<=1 for i in mask)}
    Zfull=sum(masses.values()); Zsmall=sum(selected(set(range(n))).values())
    for order in permutations(range(n)):
        mask=set(range(n)); ratio=F(1)
        for i in order:
            before=selected(mask); mask.remove(i); after=selected(mask)
            zb=sum(before.values()); za=sum(after.values())
            p=sum(w for x,w in after.items() if abs(x[i])==2)/za
            assert zb/za==1-p; count+=1
            ratio*=1/(1-p)
            for j in range(n):
                m=sum(w*x[j]**2 for x,w in after.items())/za
                old=sum(w*x[j]**2 for x,w in before.items())/zb
                cross=sum(w*x[j]**2 for x,w in after.items() if abs(x[i])==2)/za
                assert m-old==(cross-p*m)/(1-p); count+=1
                assert abs(m-old)<=4*p/(1-p); count+=1
        assert ratio==Zfull/Zsmall; count+=1
    # Domain sandwich and entropy pressure ratio algebra, for nested finite sets.
    for mask in range(1<<n):
        mid=selected({i for i in range(n) if mask>>i&1}); zm=sum(mid.values())
        assert Zsmall<=zm<=Zfull; count+=1
        assert zm/Zsmall<=Zfull/Zsmall; count+=1
        assert all((w/Zsmall)/(mid[x]/zm)==zm/Zsmall for x,w in selected(set(range(n))).items()); count+=1
    print('PASS',count,'exact rational/integer assertions; finite comparators only')

if __name__=='__main__': run()
