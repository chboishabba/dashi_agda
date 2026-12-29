"""TG135 finite controls. See Docs/physics/YMClayP408RecursivePressure20261214.md.
Axial comparison after Chatterjee DOI 10.1016/j.jfa.2016.04.032.
"""
from collections import Counter
from itertools import product
import numpy as np
import sympy as sp


def geometry(sides):
    vertices = list(product(*map(range, sides)))
    count = Counter()
    trials = 0
    for root, x, i in product(vertices, vertices, range(4)):
        if x[i]+1 == sides[i]:
            continue
        # Commute last step back through later axes, including reversed runs.
        for j in range(i+1, 4):
            for t in range(min(root[j], x[j]), max(root[j], x[j])):
                y = x[:j]+(t,)+root[j+1:]
                count[i, j, y] += 1
        trials += 1
    for (i, j, y), value in count.items():
        assert value <= len(vertices)*sides[j]
        # exact count at a fixed face
        assert value == 2*(y[j]+1)*(sides[j]-1-y[j])*int(np.prod(sides[:j]))*int(np.prod(sides[j+1:]))
    assert len(count) == sum(len(vertices)*(sides[i]-1)*(sides[j]-1)//(sides[i]*sides[j])
                             for i in range(4) for j in range(i+1, 4))
    return trials


def posterior(rng):
    # Finite smooth channel. Derivatives with respect to a common y,
    # normalized over the prior. Test the direction selected by the mark.
    for trial in range(128):
        k, d = 21, 9
        p = rng.dirichlet(np.ones(k))
        f = rng.normal(size=k)
        f -= p@f
        x = rng.normal(size=(k, 12))
        a = rng.normal(size=(12, d))
        err = rng.normal(size=(k, d))*0.01
        s = x@a + err
        y = rng.normal(size=d)*0.03
        def law(t):
            u = p*np.exp(s@t)
            return u/u.sum()
        u = law(y)
        v = (u*(f-u@f))@s
        finite = np.array([((law(y+h)-law(y-h))@f)/2e-6 for h in 1e-6*np.eye(d)])
        assert np.allclose(finite, v, atol=1e-8)
        cov = (x-u@x).T@(u[:, None]*(x-u@x))
        cap = 2*(np.linalg.norm(a, 2)**2*np.linalg.norm(cov, 2)+max((err**2).sum(1)))
        assert v@v <= cap*(u@((f-u@f)**2))+1e-12
        assert max(u/p) <= np.exp(np.ptp(s@y))+1e-12
        # Gaussian Hessian bound under compression.
        q, _ = np.linalg.qr(a)
        w = rng.normal(size=12)
        assert np.linalg.norm(q.T@(w[:, None]*q))**2 <= w@w+1e-10


if __name__ == '__main__':
    print('RP1 root-edge counts PASS', sum(geometry(s) for s in
          [(2, 2, 2, 2), (3, 4, 2, 3), (4, 2, 3, 5)]), flush=True)
    l, b, c = sp.symbols('l b c', positive=True)
    beta = l**7*b**2/c**7
    assert sp.simplify((l**9*b**4/beta)/(b/l)/(l**3*b)-c**7) == 0
    assert 16*(l/2)**3 == 2*l**3
    assert sp.Rational(9, 7)/2+1-3 == -sp.Rational(19, 14)
    assert sp.Rational(9, 7)+2-4 == -sp.Rational(5, 7)
    t = sp.Symbol('t', positive=True)
    for r in (24, 30):
        assert sp.integrate(sp.exp(-r*t), (t, 0, sp.oo)) == 1/sp.Integer(r)
    posterior(np.random.default_rng(135))
    print('6 scale identities and 128 posterior / compression trials PASS')


def character_gram():
    # Uniform quaternion group integrates degree <=2 on each edge exactly.
    # Two square words share the first edge. Independent private products
    # stay uniform. Summing three raw invariant components gives 3 per edge.
    basis = np.vstack([np.eye(4), -np.eye(4)])
    gram = np.zeros((2, 2))
    for p, q in product(basis, repeat=2):
        g = -2*np.stack([p[1:], q[1:]])
        gram += g@g.T/64
    assert np.array_equal(gram, 3*np.eye(2))
    assert 2*4*4*gram[0, 0] == 96
    print('64 Haar second-moment pairs and RP9 coefficient PASS')


if __name__ == '__main__':
    character_gram()
