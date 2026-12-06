"""Exact rational bounds for EP Section 3.3 coefficient grouping.
No numerical floating point or analytic theorem acceptance.
EP, Math. Comp. 91 (2022), DOI 10.1090/MCOM/3691.
"""
from fractions import Fraction as F
from math import isqrt, factorial

def log_interval(x, n=80):
    x=F(x)
    assert x>=1
    z=(x-1)/(x+1)
    low=2*sum((z**(2*j+1)/ (2*j+1) for j in range(n)),F(0))
    return low,low+2*z**(2*n+1)/((2*n+1)*(1-z*z))

def main():
    z=F('1.56402205'); w=F('0.94802697'); l6=F('1.79175946')
    assert log_interval(F('4.778'))[1]<=z
    assert log_interval(6)[0]>=l6
    t=F('.077')*log_interval(2)[0]
    exp_lower=sum((t**j/factorial(j) for j in range(9)),F(0))
    assert 1/exp_lower<=w
    assert F('4.778')*F('.077')*F('2.7182818283')>1
    # Constants after EP Lemma 9: retain rational upper endpoint for log(4.778).
    a,b,c,d,e,f,g,h,i=map(F,['.077','4.778','9.556','.949','.974','127.562','32.449','18.610','1.72'])
    coeffs=[F('1.737')+F('1.363')*b,
      F('1.693')+h*a*d+F('2.382')*d,
      F('11.946')+F('14.712')*b+h*(b*a+d*z)+F('8.018')*d,
      f*a*a*d+g*a*d+F('2.064')*d,
      f*2*(a*a*c*e+a*z*d)+g*(b*a+d*z)+F('6.570')*d,
      (F('79.146')-i*F('.583'))*d+f*((a*c)**2+z*z*d+2*a*c*z*e),
      1/l6+F('1.456'),
      F('1.376')+(F('8.4')*a+F('1.255'))*w,
      F('12.939')+F('1.3')+F('13.962')*b+F('8.4')*b*a+(F('8.4')*z+F('8.510'))*w]
    caps=list(map(F,['8.250','5.314','124.318','5.048','109.573','725.316','2.015','3.179','104.563']))
    for v,u in zip(coeffs,caps): assert v<u,(v,u)
    # Small integer principal correction via exact interval arithmetic.
    # pi<22/7 is the classical bound; sqrt is rounded down on a rational grid.
    primes=[p for p in range(2,75) if all(p%d for d in range(2,isqrt(p)+1))]
    L=F(0); U=F(0); cases=0
    for x in range(1,75):
        for p in primes:
            n=p
            while n<x: n*=p
            if n==x:
                lo,hi=log_interval(p)
                L+=lo; U+=hi
        loglo,_=log_interval(x,400)
        s=F(isqrt(x*10**12),10**6)
        lower=F(7,176)*s*loglo**2+F('1.6')
        assert max(abs(L-x),abs(U-x))<lower,x
        cases+=1
    print(f'PASS rounding={len(coeffs)} elementary=4 principal_integer={cases}')
if __name__=='__main__': main()
