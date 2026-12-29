"""Exact finite rational checks for BA5--7; not a Wilson mass-gap proof."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial

@lru_cache(None)
def partitions(mask):
    if not mask:
        return ((),)
    bit = mask & -mask
    rest = mask ^ bit
    out = []
    sub = rest
    while True:
        out.extend((sub | bit,) + p for p in partitions(rest ^ sub))
        if not sub:
            return tuple(out)
        sub = (sub - 1) & rest


def mul(A, B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def check():
    count = 0
    for x in (F(1, 5), F(1, 2), F(4, 5)):
        for g in (2, 4, 8, 12):
            M = 2*g+6
            ts = (0, 1, 2, g+3, g+4, g+5)
            vals = ((F(1), F(-1)), (F(1, 2), F(1)), (F(-1), F(1, 3)),
                    (F(1), F(0)), (F(-1, 3), F(1)), (F(1), F(-1, 2)))
            def P(t):
                u, v = (1+x**t)/2, (1-x**t)/2
                return ((u,v),(v,u))
            Z = 1+x**M
            @lru_cache(None)
            def moment(mask):
                ids = [i for i in range(6) if mask>>i&1]
                if not ids:
                    return F(1)
                B = ((F(1),F(0)),(F(0),F(1)))
                for i,j in zip(ids,ids[1:]+ids[:1]):
                    gap = (ts[j]-ts[i])%M or M
                    d,e = vals[i]
                    B = mul(mul(B,((d,F(0)),(F(0),e))),P(gap))
                return (B[0][0]+B[1][1])/Z
            def independent(mask):
                return moment(mask&7)*moment(mask&56)
            def cumulant(mask, fun):
                acc = F(0)
                for p in partitions(mask):
                    term = F((-1)**(len(p)-1)*factorial(len(p)-1))
                    for b in p:
                        term *= fun(b)
                    acc += term
                return acc
            for mask in range(1,64):
                if not (mask&7 and mask&56):
                    continue
                m = mask.bit_count()
                assert abs(moment(mask)-independent(mask)) <= 8*x**g; count += 1
                assert cumulant(mask,independent)==0; count += 1
                assert abs(cumulant(mask,moment)) <= 8*m*factorial(m)*2**(m-1)*x**g; count += 1
            # Taylor coefficients of the normalized two-mark covariance,
            # for A=sum of four fixed path insertions, via subset exponential.
            # Mixed derivative in four distinct coupling variables uses each
            # source once, so ordinary subset convolution is exact.
            src = (1,2,4,5); marks = (0,3)
            def jet(extra):
                return [moment(extra | sum(1<<src[i] for i in range(4) if mask>>i&1)) for mask in range(16)]
            def conv(a,b):
                out=[]
                for mask in range(16):
                    v=F(0);sub=mask
                    while True:
                        v += a[sub]*b[mask^sub]
                        if not sub: break
                        sub=(sub-1)&mask
                    out.append(v)
                return out
            def divide(a,b):
                out=[F(0)]*16
                for mask in range(16):
                    v=a[mask];sub=mask
                    while sub:
                        v-=b[sub]*out[mask^sub];sub=(sub-1)&mask
                    out[mask]=v/b[0]
                return out
            z=jet(0); a,b,c=(divide(jet(extra),z) for extra in (1,8,9))
            ab=conv(a,b)
            for mask in range(16):
                union=9|sum(1<<src[i] for i in range(4) if mask>>i&1)
                assert c[mask]-ab[mask]==cumulant(union,moment);count+=1
    print(f'PASS {count} exact rational assertions')

if __name__=='__main__':
    check()
