"""Exact combinatorial regression for all-depth axial analytic jet bounds.
Not an analytic Wilson integration, RG, or continuum test.
"""
from math import factorial, comb
from fractions import Fraction as Q
import sympy as s


def run():
    checks = 0
    # Ordered compositions of n into k positive parts. The weighted set
    # partition count (k-1)! prod |B|! equals n!/k times this count.
    # Independently compute weighted set partitions by selecting the block
    # containing the least label, using binomial choices.
    W = {(0,0): 1}
    for n in range(1, 65):
        for k in range(1, n+1):
            W[n,k] = sum(comb(n-1,j-1)*factorial(j)*W.get((n-j,k-1),0)
                         for j in range(1,n+1))
            assert factorial(k)*W[n,k] == factorial(n)*comb(n-1,k-1)
            checks += 1
        total = sum(factorial(k-1)*W[n,k] for k in range(1,n+1))
        assert total <= factorial(n)*2**(n-1)
        assert Q(total,factorial(n)) == sum(Q(comb(n-1,k-1),k) for k in range(1,n+1))
        checks += 2
    # Formal normalized log derivative coefficients via independent
    # logarithmic derivative and exponential generating recurrence.
    for seed in range(1,9):
        for n in range(1,11):
            a = [Q(1)] + [Q((-1)**(j+seed)*(j+seed), j+1) for j in range(1,n+1)]
            l = [Q(0)]*(n+1)
            for j in range(1,n+1):
                l[j] = a[j] - sum(comb(j-1,k-1)*l[k]*a[j-k] for k in range(1,j))
            t=s.Symbol('t'); poly=sum(s.Rational(v.numerator,v.denominator)*t**j/factorial(j) for j,v in enumerate(a))
            # Truncated log(1+u) with coefficient extraction, exact rational polys
            u=s.Poly(poly-1,t); trunc=s.Poly(0,t); term=s.Poly(1,t)
            for k in range(1,n+1):
                tmp=term*u
                term=s.Poly.from_dict({mon:coef for mon,coef in tmp.terms() if mon[0]<=n},t)
                trunc += term*s.Rational((-1)**(k-1),k)
            for j in range(1,n+1):
                assert trunc.nth(j)*factorial(j)==s.Rational(l[j].numerator,l[j].denominator)
                checks+=1
    # Exact negative control: log of a normalized complex mixture can have zeros.
    # Equal mixture of exp(+z), exp(-z) is cosh(z), with cosh(i*pi/2)=0.
    assert s.cosh(s.I*s.pi/2)==0
    checks+=1
    print(f'{checks} exact assertions PASS')


if __name__=='__main__':
    run()
