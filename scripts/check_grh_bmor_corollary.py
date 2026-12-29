from fractions import Fraction as Q

# Positive atanh series with an explicit geometric remainder.
def log_interval(x, n=40):
    assert x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    def core(v):
        z = (v-1)/(v+1)
        lo = 2*sum((z**(2*j+1)/Q(2*j+1) for j in range(n)), Q(0))
        hi = lo + 2*z**(2*n+1)/(Q(2*n+1)*(1-z*z))
        return lo, hi
    a,b = core(x)
    c,d = core(Q(2))
    return a+k*c,b+k*d

# Alternating arctan bounds for Machin's formula.
def atan_interval(x, n=20):
    a = sum(((-1)**j*x**(2*j+1)/Q(2*j+1) for j in range(n)), Q(0))
    b = a+(-1)**n*x**(2*n+1)/Q(2*n+1)
    return min(a,b),max(a,b)

a,b = atan_interval(Q(1,5))
c,d = atan_interval(Q(1,239))
pi_lo = 16*a-4*d
assert pi_lo > Q(314159,100000)
shift = Q(502,1000)
assert log_interval(Q(314159,100000)*Q(10,19))[0] > shift
for slope, cap in ((Q(247,1000),Q(6894,1000)),(Q(298,1000),Q(4358,1000))):
    delta = slope-Q(22737,100000)
    upper = 2*log_interval(2/delta)[1]-2+delta-Q(1,4)-slope*shift
    assert upper < cap
    print('slope', slope, 'certified intercept upper', float(upper))
lo,hi = log_interval(Q(5))
assert lo > Q(1567,1000) and hi < Q(162,100)
assert Q(5)*(Q(162,100)-1) < Q(4358,1000)
print('PASS 7 exact rational inequalities; decimal displays only')
