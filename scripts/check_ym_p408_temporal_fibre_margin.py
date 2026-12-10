"""BA18--20: finite bridge/weighted block counting checks and SU2 kernel diagnostic.
The analytic coupling argument, not finite tests, proves the anisotropic strip.
No isotropic gap or continuum claim.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, exp, log
import numpy as np
from scipy.special import ive


def p(x, y, n, r):
    return (1 + (1 if x == y else -1) * r**n) / 2


def bridge_checks():
    count = 0
    for r in (F(1, 8), F(1, 3), F(1, 2), F(3, 4)):
        for m in range(2, 25):
            eps = r**m
            if eps > F(1, 8):
                continue
            for h in range(1, 5):
                paths = list(product((0, 1), repeat=h))
                ref = [F(1, 2) * prod(p(x, y, 1, r) for x, y in zip(z, z[1:])) for z in paths]
                laws = []
                for u, v in product((0, 1), repeat=2):
                    law = [p(u, z[0], m, r) * prod(p(x, y, 1, r) for x, y in zip(z, z[1:])) * p(z[-1], v, m, r) / p(u, v, 2*m+h-1, r) for z in paths]
                    assert sum(law) == 1; count += 1
                    for a, b in zip(law, ref):
                        assert (1-eps)**2/(1+eps) <= a/b <= (1+eps)**2/(1-eps); count += 1
                    assert sum(abs(a-b) for a, b in zip(law, ref))/2 <= 4*eps; count += 1
                    laws.append(law)
                for a, b in product(laws, repeat=2):
                    assert sum(abs(x-y) for x, y in zip(a, b))/2 <= 8*eps; count += 1
    return count


def prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def block_checks():
    count = 0
    eps = F(1, 256)
    for m in (2, 3, 7, 11):
        L = 64*m; M = 2*L+7
        blocks = [{(t+j)%M for j in range(L)} for t in range(M)]
        for u in (0, 1, L-1, L, M-1):
            assert sum(u in block for block in blocks) == L; count += 1
            left = [(u+1)%M]; right = [(u-L)%M]
            ends = [i for i in range(M) if u not in blocks[i] and ((i-1)%M == u or (i+L)%M == u)]
            assert sorted(ends) == sorted(left+right); count += 1
            assert sum(bool(block & {u, (u+1)%M}) for block in blocks) == L+1; count += 1
            for t in ends:
                for v in blocks[t]:
                    d = min((u-v)%M, (v-u)%M)
                    assert d <= L; count += 1
            for A in (0, L, M-1):
                w = [exp(-min((v-A)%M, (A-v)%M)/L) for v in range(M)]
                for t in ends:
                    assert max(w[v] for v in blocks[t]) <= exp(1)*w[u]+1e-14; count += 1
        for j in range(257):
            s = F(j, 256*256*L)
            b = 2*m + 8*eps*L + 4*s*L**2
            budget = 2*b/L + 12*s*L
            assert budget <= F(13, 64); count += 1
            assert 1 - 3*budget >= F(25, 64); count += 1
    # SU2 geometric coefficient envelope, at the chosen rational z bound.
    z = F(1, 2048)
    assert (1+z)/(1-z)**3 - 1 < F(1, 256); count += 1
    return count


def su2_diagnostic():
    count = 0
    print('beta,r,m_generic,m_SU2,L_SU2,s_max,partial_trace_at_m_SU2')
    for beta in (2.3, 5., 10., 20., 50., 100., 200., 500.):
        r = ive(2, beta)/ive(1, beta)
        # k_beta normalized relative to Haar: Z(beta)=2 I1(beta)/beta.
        B = (2*ive(1, 2*beta)/(2*beta))/(2*ive(1, beta)/beta)**2 - 1
        m0 = max(2, 2+ceil(log(256*B)/(-log(r))))
        m1 = max(2, ceil(log(2048)/(-log(r))))
        assert B*r**(m0-2) <= 1/256+1e-14; count += 1
        assert r**m1 <= 1/2048+1e-14; count += 1
        labels = np.arange(1, 129)
        c = ive(labels+1, beta)/ive(1, beta)
        assert np.all(c <= r**labels+1e-14); count += len(labels)
        actual_partial = np.sum((labels+1)**2*c**m1)
        z = r**m1
        assert actual_partial <= (1+z)/(1-z)**3-1+1e-14; count += 1
        L = 64*m1
        print(f'{beta:g},{r:.8f},{m0},{m1},{L},{1/(256*L):.8g},{actual_partial:.8g}')
    return count


if __name__ == '__main__':
    print('PASS rational bridge assertions:', bridge_checks())
    print('PASS block and weighted-distance assertions:', block_checks())
    print('PASS numerical SU2 kernel checks:', su2_diagnostic())
