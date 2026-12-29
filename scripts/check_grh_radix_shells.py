"""Exact public analytic shell and oriented majorant regressions; not a kernel proof."""
from fractions import Fraction as F
from math import isqrt


def floorlog(b, n):
    j = 0
    while n >= b:
        n //= b
        j += 1
    return j


def main():
    addresses = 0
    for b in range(2, 17):
        for n in range(-2048, 2049):
            if abs(n) <= 1:
                continue
            m = abs(n)-1
            j = floorlog(b,m)
            lo, hi = b**j, b**(j+1)
            assert lo <= m < hi
            assert (lo+1 <= n <= hi) or (-hi <= n <= -lo-1)
            assert m+4 <= (b+3)*lo
            addresses += 1
    cardinalities = 0
    for b in range(2, 17):
        for j in range(5):
            lo, hi = b**j,b**(j+1)
            assert 2*(hi-lo) == 2*(b-1)*lo
            cardinalities += 1
    prefixes = 0
    for b in range(2, 17):
        for B,c in [(F(0),F(1)),(F(1,3),F(7,5)),(F(3),F(0))]:
            for J in range(8):
                def R(k):
                    return (F(b,b-1)*(B+k*c)+F(b,(b-1)**2)*c)/b**k
                s=F(0)
                for m in range(32):
                    assert s == R(J)-R(J+m) and s <= R(J)
                    s += (B+(J+m)*c)/b**(J+m)
                    prefixes += 1
    # Scaled derivative majorants on rational v=e^u and x,h.
    # The exp-half factor is bounded by sqrt(x+h) on both supports;
    # compare squares to avoid floating point.
    majorants=0
    for x in range(2,33):
        for h in range(1,13):
            for i in range(1,4*(x+h)+5):
                v=F(i,4)
                def jet(t):
                    if t<=0: return F(0),F(0),F(0)
                    if t>=1: return F(1),F(0),F(0)
                    return t**3*(10-15*t+6*t*t),30*t*t*(1-t)**2,60*t*(1-t)*(1-2*t)
                s0,d0,dd0=jet(v-1)
                s1,d1,dd1=jet((v-x)/h)
                w=s0-s1
                a,b=d0*v,d1*v/h
                c,d=dd0*v*v,dd1*(v/h)**2
                assert w>=0 and a>=0 and b>=0 and a*b==0
                assert abs(w/2+a-b)<=w/2+a+b
                assert abs(w/4+2*(a-b)+c-d)<=w/4+2*(a+b)+abs(c)+abs(d)
                if a+b+abs(c)+abs(d): assert v<=x+h
                majorants+=1
    print(f'PASS addresses={addresses} cardinalities={cardinalities} prefixes={prefixes} majorants={majorants}')


if __name__=='__main__': main()
