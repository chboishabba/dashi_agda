"""TG172. Joint negative control for TG143, TG169 and W6 (DASHI deduction).
Positive three-state transfer with the exact magnetic sandwich and swap.
No claim of Wilson realization. See YMClayP408MidpointVirial20261214.md.
"""
from sympy import Matrix, Rational as Q, diag, trace


def test(eps):
    q = Q(16, 25)
    h = diag(0, 1, 0)
    k = Matrix([[1, eps**3, eps**3], [eps**3, q, eps], [eps**3, eps, q]])
    assert k.is_positive_definite and min(k) > 0
    def state(r):
        # r = exp(s/2). The integrated derivative is the defect difference.
        root = diag(1, r, 1)
        p = (root*k*root)**16
        p = p/trace(p)
        purity = trace(p*p)
        return 1-purity, purity*trace(p*h)-trace(p*p*h)
    low, mid, high = [state(r) for r in (Q(97,100), 1, Q(21,20))]
    assert low[0] < Q(1,414) < mid[0] < Q(1,207) < high[0]
    assert mid[1] > Q(1,2000)
    # T = 16, b = 2, u = 1, v = 3.
    x = k**2*(h*k**2-k**2*h)*k**4
    y = k*(h*k**4+k**4*h-2*k**2*h*k**2)*k**3
    j = k**3*h*k**5
    d, e = trace(x.T*x), trace(y.T*y)
    assert trace(j.T*y) == d and 0 < e < 50*eps**2*d
    return e/d


if __name__ == "__main__":
    ratios = [test(Q(1, 10**j)) for j in range(2, 8)]
    assert all(a > b for a,b in zip(ratios, ratios[1:]))
    print("PASS: crossing with decreasing matched E/D", [float(r) for r in ratios])
