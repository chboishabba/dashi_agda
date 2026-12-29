from math import isqrt, gcd
from fractions import Fraction

def floorlog(b,n):
    j=0
    while n>=b:
        n//=b
        j+=1
    return j

def main():
    scales=0
    for x in range(2,10001):
        h=isqrt(x)+1
        assert x<=h*h and h<=x and (h-1)**2<=x
        for b in (2,3,5,9,16):
            j=floorlog(b,h)+1
            assert h<b**j<=b*h
            scales+=1
    # Lambda is represented by its integer coefficient in the formal
    # log-prime basis, so no numerical logarithm enters the correction.
    N=256
    primes=[p for p in range(2,N+1) if all(p%d for d in range(2,isqrt(p)+1))]
    counts=0
    for q in range(1,129):
        for p in primes:
            power=p; missing=0; total=0
            for x in range(1,N+1):
                if x==power:
                    total+=1
                    missing+=int(gcd(x,q)>1)
                    power*=p
                assert missing==(floorlog(p,x) if q%p==0 else 0)
                assert total-missing==(0 if q%p==0 else total)
                counts+=1
    print(f'PASS scales={scales} principal_prime_power_coordinates={counts}')
if __name__=='__main__': main()
