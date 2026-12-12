"""JMD/DASHI: regular root sequence on a certified reciprocal-precision oracle.
Independent rational checks; not a Bishop/Agda kernel receipt.
"""
from fractions import Fraction as Q
from math import isqrt
from itertools import product


def root_approx(seq,n):
    if n==0:return Q(0)
    if n<0:raise ValueError('precision')
    q=max(Q(0),seq(64*n*n));mesh=8*n
    return Q(isqrt(q.numerator*mesh*mesh//q.denominator),mesh)


def main():
    # Exact admitted sample errors, including clipping near zero.
    fixtures=[(lambda n,d=d,s=s:d+Q(s,n),lambda x,d=d:x<=d,lambda x,d=d:x>=d)
              for d,s in product((Q(0),Q(1,10**6),Q(1,4),Q(1,2),Q(1)),(-1,0,1))]
    # d=sqrt(1/2), checked using rational squares, no floating roots.
    fixtures.append((lambda n:Q(isqrt(n*n//2),n),lambda x:x<=0 or x*x<=Q(1,2),lambda x:x>=0 and x*x>=Q(1,2)))
    count=0;regular=0;semantic=0
    for seq,le,ge in fixtures:
        values={n:root_approx(seq,n) for n in range(1,33)}
        for n,a in values.items():
            error=Q(1,4*n)
            assert le(max(Q(0),a-error)**2) and ge((a+error)**2)
            assert le(a*a-Q(9,16*n)) and ge(a*a+Q(9,16*n));count+=1
            # Actual multiplication precision p=2*K*n, K>=1; d sampled at n.
            for K in (1,2,5):
                x=root_approx(seq,2*K*n);d=seq(n)
                assert abs(x*x-d)<=Q(2,n);semantic+=1
            if le(Q(1,4)):assert root_approx(seq,4)>Q(1,4)
        for m,n in product(values,repeat=2):
            assert abs(values[m]-values[n])<=Q(1,4*m)+Q(1,4*n);regular+=1
    print(f'PASS {count} root/square enclosures; {regular} cross-precision regularity controls; {semantic} vendor-product-precision controls; {len(fixtures)} reciprocal-precision oracles')
if __name__=='__main__':main()
