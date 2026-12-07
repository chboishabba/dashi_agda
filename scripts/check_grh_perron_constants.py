from fractions import Fraction as F
from math import factorial

# Positive log arguments only. Atanh series after exact range reduction.
def unit_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    n = 40
    s = 2*sum((z**(2*j+1)/ (2*j+1) for j in range(n)), F(0))
    return s, s+2*z**(2*n+1)/((2*n+1)*(1-z*z))

def log_bounds(x):
    assert x >= 1
    k = 0
    while x > 2:
        x /= 2
        k += 1
    a,b = unit_log(x)
    l,u = unit_log(F(2))
    return a+k*l,b+k*u

def exp_upper(x):
    assert 0 <= x <= 2
    scale = 10**18
    x = F(-((-x.numerator*scale)//x.denominator),scale)
    n = 40
    return sum((x**j/factorial(j) for j in range(n+1)), F(0)) + x**(n+1)/factorial(n+1)/(1-x/(n+2))

l2,_ = log_bounds(F(2))
l54,u54 = log_bounds(F(5,4))
c = 1+1/l2
A = exp_upper(c*u54)
E = exp_upper(F(1))/l54
slo,shi = F('1.414213562373095048'),F('1.414213562373095049')
assert slo*slo < 2 < shi*shi
# Euler constant <= H_N-log N-1/(2(N+1)), by telescoping and integral comparison.
N = 1000
gamma = sum((F(1,k) for k in range(1,N+1)),F(0))-log_bounds(F(N))[0]-F(1,2*(N+1))
central = log_bounds(2+shi/4)[1]/l2*(F(9,20)+1/slo)*exp_upper(c*log_bounds(1/(1-1/(5*slo)))[1])
checks = [(central,'2.074'),((1+A)/2,'1.363'),(E+u54/2,'12.294'),(E*gamma,'7.032'),(E*F('0.478'),'5.823'),(4+5*A,'12.624'),(4*u54,'0.893')]
for value,cap in checks:
    assert value < F(cap), cap
print('PASS', len(checks), 'rational upper bounds and sqrt bracket')
