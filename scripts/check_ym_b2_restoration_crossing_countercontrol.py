"""Positive-transfer countercontrol to necessity of no-crossing restoration.
Analytic limits in proof owner; high-precision numerical controls only.
Not a Wilson transfer, continuum construction, or counterexample to B2.
"""
import mpmath as m

m.mp.dps = 80
checks = 0
for n in (100, 1000, 10000, 100000):
    a = 1/m.mpf(n)
    beta = m.log(n)
    b = 1/beta
    j = 4
    L = 4*j+4

    def compute(t):
        global checks
        q = (1-b)*t
        off = a*a*m.sqrt(t)
        dl = m.sqrt((1-q)**2+4*off**2)
        l0 = (1+q+dl)/2
        l1 = (1+q-dl)/2
        assert 0 < l1 < l0
        checks += 1
        y = (l1/l0)**n
        F2 = off**2/(a*a*dl**2)
        D = F2*(1-y)**2*(y**j+y**(L-j-2))/(1+y**L)
        E = D*(1-y)**2/y
        return D, E, y

    anchor = compute(1)
    middle = compute(1/(1-b))
    end = compute((1+a)/(1-b))
    eps = end[0]/16

    def R(x):
        D, E, _ = x
        return (E+eps)/(D+E/4+eps)

    assert R(anchor) > m.mpf('0.99'); checks += 1
    assert R(middle) < m.mpf('0.25'); checks += 1
    assert R(end) > m.mpf('0.5'); checks += 1
    assert middle[0] > eps; checks += 1
    assert end[1]/end[0] > m.mpf(13)/60; checks += 1
    assert abs(-m.log(end[2])-1) < m.mpf('0.01'); checks += 1
    print(n, *(m.nstr(R(x), 12) for x in (anchor, middle, end)),
          'physical endpoint gap', m.nstr(-m.log(end[2]), 12))
print('PASS', checks, 'high-precision comparisons (not exact or Wilson)')
