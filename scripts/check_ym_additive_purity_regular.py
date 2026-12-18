from fractions import Fraction as Q
from random import Random

rng = Random(369410)
checks = 0

# Arbitrarily correlated full-history law. W is bounded; no lower
# bound on E W or probability of an individual configuration.
for n in (2, 3, 5, 9, 17):
    for _ in range(100):
        weights = [rng.randrange(1, 100) for i in range(n)]
        w = [Q(rng.randrange(101), 100) / rng.choice((1, 10, 10**8)) for i in range(n)]
        x = [Q(rng.randrange(-100, 101), 100) for i in range(n)]
        good = [True] + [bool(rng.randrange(2)) for i in range(n-1)]
        def E(v, mask):
            return sum(a*b for a,b,g in zip(weights,v,mask) if g) / sum(a for a,g in zip(weights,mask) if g)
        all_ = [True]*n
        bad = Q(sum(a for a,g in zip(weights,good) if not g), sum(weights))
        wx = [a*b for a,b in zip(w,x)]
        cov = E(wx,all_) - E(w,all_)*E(x,all_)
        covg = E(wx,good) - E(w,good)*E(x,good)
        assert abs(E(w,all_)-E(w,good)) <= bad; checks += 1
        assert abs(E(x,all_)-E(x,good)) <= 2*bad; checks += 1
        assert abs(E(wx,all_)-E(wx,good)) <= 2*bad; checks += 1
        assert abs(cov-covg) <= 5*bad; checks += 1
        if bad:
            bad_mask = [not g for g in good]
            covb = E(wx,bad_mask)-E(w,bad_mask)*E(x,bad_mask)
            assert cov == (1-bad)*covg+bad*covb+bad*(1-bad)*(E(w,good)-E(w,bad_mask))*(E(x,good)-E(x,bad_mask)); checks += 1

# Finite-volume counts and a polynomial prefactor killed by a cube tail.
for t in range(16, 257):
    v = (2*t)**3
    nsp = 3*v
    sites = t*v
    assert 2*t*nsp == 6*sites; checks += 1
    assert 2*sites == 16*t**4; checks += 1
    # Replace e^-P by a larger 2^-P for exact arithmetic.
    r = max(3, (t.bit_length() | 1))
    p = 6*(r-1)**2*r**2
    eps = Q(2*sites, 2**p)
    bound = 10*t*nsp*t.bit_length()*eps
    assert bound < Q(1, t**4); checks += 1

print(f'{checks} exact rational assertions PASS')
