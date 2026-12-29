"""TG138 PS1–10 controls. See Docs/physics/YMClayP408PinnedSlab20261214.md.
Wilson DOI 10.1103/PhysRevD.10.2445. Finite tests only.
"""
import numpy as np
import sympy as sp
from fractions import Fraction as Q
from itertools import product

rng = np.random.default_rng(137)


def normalize(x):
    return x/np.linalg.norm(x, axis=-1, keepdims=True)


def quaternion(x, y):
    return np.r_[x[0]*y[0]-x[1:]@y[1:],
                 x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:], y[1:])]


def bridge():
    # Two interior times, four interacting links. A fixed positive cubature.
    w = normalize(rng.normal(size=(320, 2, 4, 4)))
    scalar = np.array([[quaternion(quaternion(a, b), quaternion(c, d))[0]
                        for a, b, c, d in pair] for pair in w])
    inner = scalar.sum(1)+(w[:, 0]*w[:, 1]).sum((1, 2))
    beta = 1.7
    x = beta*(1-scalar[:, 0])
    def law(pins):
        v = beta*(inner+(pins*w).sum((1, 2, 3)))
        p = np.exp(v-v.max())
        return p/p.sum()
    for i in range(64):
        pins = normalize(rng.normal(size=(2, 4, 4)))
        p = law(pins)
        h = np.zeros_like(pins)
        side = i % 2
        link = (i//2) % 4
        h[side, link] = rng.normal(size=4)
        h -= pins*(pins*h).sum(-1, keepdims=True)
        dz = beta*(w*h).sum((1, 2, 3))
        analytic = (p*(x-p@x))@dz
        finite = (law(normalize(pins+1e-6*h))-law(normalize(pins-1e-6*h)))@x/2e-6
        assert abs(finite-analytic) < 2e-8


def hessian():
    # Bad boundary interaction -48 beta. Gaussian pins repair the negative block.
    for r in range(1, 50):
        m = 2*r-1
        d = np.diff(np.eye(m+2), axis=0)[:, 1:-1]
        gram = d.T@d
        assert np.linalg.eigvalsh(gram)[0] >= 1/(4*r*r)
        k = np.kron(gram, np.eye(3))
        mask = np.zeros(len(k))
        mask[r-1::7] = 1
        pert = rng.normal(size=(len(k), 4))
        pert = pert@pert.T
        pert *= .1/r**2 / np.linalg.norm(pert)
        damaged = k-pert-48*np.diag(mask)
        assert np.linalg.eigvalsh(damaged)[0] < 0
        assert np.linalg.eigvalsh(damaged+49*np.diag(mask))[0] >= .15/r**2
    x, y, a = sp.symbols('x y a', real=True)
    assert sp.diff((x-y)**2*a/2, x, 2) == a
    assert sp.integrate(sp.exp(-(x-y)**2/2)/sp.sqrt(2*sp.pi), (y,-sp.oo,sp.oo)) == 1


def posterior():
    # Nonuniform hidden pins S, cut X, observation Y. Exact rational arithmetic.
    for trial in range(32):
        p = {(s,x): Q(int(rng.integers(1,40))) for s,x in product(range(4),range(5))}
        total = sum(p.values())
        p = {k:v/total for k,v in p.items()}
        ps = [sum(p[s,x] for x in range(5)) for s in range(4)]
        f = [Q(int(i)) for i in rng.integers(-4,5,size=5)]
        b = [sum(p[s,x]*x for x in range(5))/ps[s] for s in range(4)]
        a = [sum(p[s,x]*f[x] for x in range(5))/ps[s] for s in range(4)]
        assert sum(ps[s]*a[s]**2 for s in range(4)) <= sum(v*f[x]**2 for (s,x),v in p.items())
        for y in range(5):
            l = [Q(1+5*(x==y),10) for x in range(5)]
            z = sum(v*l[x] for (s,x),v in p.items())
            w = [sum(p[s,x]*l[x] for x in range(5))/z for s in range(4)]
            mean = sum(w[s]*a[s] for s in range(4))
            c = sum(w[s]*(a[s]-mean)*b[s] for s in range(4))
            pair = sum(w[s]*w[t]*(a[s]-a[t])*(b[s]-b[t])/2
                       for s,t in product(range(4),repeat=2))
            assert c == pair
            res = sum(v*l[x]*(a[s]-mean)*(x-b[s])/z for (s,x),v in p.items())
            assert res**2 <= sum(w[s]*(a[s]-mean)**2 for s in range(4))*sum(
                v*l[x]*(x-b[s])**2/z for (s,x),v in p.items())
            # Independently redraw X' given S. Likelihood stays on the first X.
            assert mean == sum(v*l[x]*p[s,u]*f[u]/ps[s]/z
                               for (s,x),v in p.items() for u in range(5))


def heat():
    # Product Gaussian linear block benchmark for PS4 and its small-time limit.
    for r,t in product(range(1,9),np.geomspace(1e-8,20,24)):
        beta = 97.
        var = r*r/beta
        frac = var/(var+2*t)
        assert 0 < frac <= min(1,var/(2*t))
        if t == 1e-8:
            assert frac > .999
    assert Q(1,7)*6 < 1 and 1-Q(5,7) > Q(1,8)
    assert (3*Q(1,3)-1)/2 == 0


if __name__ == '__main__':
    for test in (bridge,hessian,posterior,heat):
        test()
        print(test.__name__, 'PASS', flush=True)


def redraw():
    for _ in range(64):
        p = rng.random((12, 19))
        p /= p.sum()
        amp = p/np.sqrt(p.sum(1)[:,None]*p.sum(0)[None,:])
        k = amp.T@amp
        eig = np.linalg.eigvalsh(k)
        assert eig.min() > -1e-12 and abs(eig.max()-1)<1e-12
        for m in (1,2,9,31):
            d = np.eye(len(k))-np.linalg.matrix_power(k,m)
            assert np.linalg.eigvalsh(m*(np.eye(len(k))-k)-d@d).min() > -1e-11
    # Raw mark projection cannot be substituted for the padded prediction.
    raw = np.array([[-1.,-1.],[1.,1.]])
    assert np.all(raw.mean(0)==0) and np.all(raw.mean(1)**2==1)


if __name__ == '__main__':
    redraw()
    print('256 repeated redraw matrix comparisons and raw-mark countercontrol PASS')


def gram():
    # Correlated, non-centred score contractions. Both lengths and a
    # surviving mixed term. The bound uses the diagonal norm itself.
    for j in range(128):
        z = rng.uniform(.02,.45)
        raw = rng.normal(size=(17,2))
        lengths = np.array([4,6])
        base = raw*z**lengths
        delta = z**(lengths+4)*rng.uniform(-1,1,size=raw.shape)
        actual = base+delta
        matrix = np.array([[12.,3.],[3.,18.]])
        h = np.sum(actual**2)
        r = 34*z**16
        diff = abs(np.sum((actual@matrix)*actual-(base@matrix)*base))
        assert diff <= np.linalg.norm(matrix,2)*(2*np.sqrt(h*r)+r)+1e-14
    theta = sp.symbols('theta', real=True)
    assert sp.simplify(1+16*(theta-1)/8-(2*theta-1)) == 0
    assert 2*Q(7,16)-1 < 0 < (7*Q(7,16)-3)/4


if __name__ == '__main__':
    gram()
    print('128 mixed Gram trials and crossover exponents PASS')
