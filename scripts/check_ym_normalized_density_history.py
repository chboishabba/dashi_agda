"""Exact finite tests of common-density martingale comparison, not Wilson integration."""
from fractions import Fraction as Q
from random import Random


def expectation(weights, values):
    return sum((w * v for w, v in zip(weights, values)), Q(0))


def project(weights, values, labels):
    numer, denom = {}, {}
    for w, v, h in zip(weights, values, labels):
        numer[h] = numer.get(h, Q(0)) + w*v
        denom[h] = denom.get(h, Q(0)) + w
    return [numer[h]/denom[h] if denom[h] else Q(0) for h in labels]


def sub(a, b):
    return [x-y for x, y in zip(a, b)]


def mul(a, b):
    return [x*y for x, y in zip(a, b)]


def run():
    rng = Random(20261205)
    checks = 0
    for trial in range(240):
        n = 32
        raw = [Q(rng.randrange(1, 8)) for _ in range(n)]
        mu = [x/sum(raw) for x in raw]
        if trial % 3 == 0:
            good = [int(i >= 1+trial % 5) for i in range(n)]
            mass = expectation(mu, good)
            w = [Q(x)/mass for x in good]
        elif trial % 3 == 1:
            raw = [Q(rng.randrange(8, 17), 8) for _ in range(n)]
            mass = expectation(mu, raw)
            w = [x/mass for x in raw]
        else:
            w = [Q(1)]*n
        nu = mul(mu, w)
        eta2 = expectation(mu, [(x-1)**2 for x in w])
        assert sum(nu) == 1 and min(w) >= 0 and max(w) <= 2
        checks += 1
        f = [Q(rng.randrange(-7, 8), 7) for _ in range(n)]
        g = [Q(rng.randrange(-9, 10), 9) for _ in range(n)]
        m, k = max(map(abs, f)), max(map(abs, g))
        order = list(range(n)); rng.shuffle(order)
        labels = [[0]*n] + [[i//(2**(5-j)) for i in order] for j in range(1, 6)]
        pold = [Q(1)]*n
        aold = [[expectation(nu, h)]*n for h in (f, g)]
        bold = [[expectation(mu, h)]*n for h in (f, g)]
        eold = [[expectation(mu, mul([x-1 for x in w], h))]*n for h in (f, g)]
        sumerr = [Q(0), Q(0)]
        diff = Q(0)
        cov_mu, cov_nu = Q(0), Q(0)
        for lab in labels[1:]:
            p = project(mu, w, lab)
            a = [project(nu, h, lab) for h in (f, g)]
            b = [project(mu, h, lab) for h in (f, g)]
            e = [project(mu, mul([x-1 for x in w], h), lab) for h in (f, g)]
            da = [sub(x,y) for x,y in zip(a,aold)]
            db = [sub(x,y) for x,y in zip(b,bold)]
            for i in range(2):
                left = sub(mul(p, da[i]), db[i])
                right = sub(sub(e[i],eold[i]), mul(aold[i],sub(p,pold)))
                assert left == right
                sumerr[i] += expectation(mu, [x*x for x in left])
                checks += 1
            cm = expectation(mu, mul(*db))
            cn = expectation(nu, mul(*da))
            assert cn == expectation(mu, mul(p, mul(*da)))
            checks += 1
            diff += abs(cn-cm); cov_mu += cm; cov_nu += cn
            pold,aold,bold,eold = p,a,b,e
        assert sumerr[0] <= 4*m*m*eta2 and sumerr[1] <= 4*k*k*eta2
        assert diff*diff <= 225*m*m*k*k*eta2
        assert cov_mu == expectation(mu,mul(f,g))-expectation(mu,f)*expectation(mu,g)
        assert cov_nu == expectation(nu,mul(f,g))-expectation(nu,f)*expectation(nu,g)
        checks += 4
    print(f'{checks} exact rational assertions PASS (240 finite nested probability towers)')


if __name__ == '__main__':
    run()
