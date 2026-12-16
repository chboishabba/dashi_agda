"""TG129 MC1–9. See Docs/physics/YMClayP408MatchedCut20261214.md.
Wilson DOI 10.1103/PhysRevD.10.2445, Nielsen DOI 10.3390/e24030421.
Deterministic finite controls. No lattice gap inference.
"""
import itertools
import numpy as np
import sympy as sp
from scipy.special import ive
from scipy.integrate import quad


def log_z(v):
    r = np.linalg.norm(v, axis=-1)
    safe = np.where(r == 0, 1., r)
    return np.where(r == 0, 0., safe + np.log(2*ive(1, safe)/safe))


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2e-9, atol=2e-10)


def local():
    a, b, g = sp.symbols("a b g")
    assert sp.cancel((a+g)**2/b-a**2-2*a*g+(b-1)*a**2-(g-(b-1)*a)**2/b) == 0
    for r in [0., .01, 1., 6., 60., 600.]:
        integral = quad(lambda t: 2/np.pi*np.sin(t)**2*np.exp(r*(np.cos(t)-1)),
                        0, np.pi, epsabs=1e-14)[0]
        close(log_z([r, 0, 0, 0])-r, np.log(integral))
        # Density at disk centre, including the uniform limit.
        close(quad(lambda x: 2*x*ive(0, r*np.sqrt(1-x*x)) *
                   np.exp(r*(np.sqrt(1-x*x)-1))/integral, 0, 1)[0], 1.)
    print("MC9 symbolic and six Haar / plane quadratures PASS", flush=True)


def unit(rng, n):
    x = rng.normal(size=(n, 4))
    return x / np.linalg.norm(x, axis=1)[:, None]


def trial(rng, beta, s, h):
    # Three exterior states with correlated two-link arms.
    kernels, arms, marks = [], [], []
    for i in range(3):
        pair = []
        y, yp = unit(rng, 3), unit(rng, 3)
        A, Ap = beta*unit(rng, 4).sum(0), beta*unit(rng, 4).sum(0)
        if i == 0:
            A = -2*s*y[0]
        if i == 1:
            y[1] = -y[0]
        for t in (s, s+h):
            z = log_z(A+t*(y[:, None]+y)) + log_z(Ap+beta*(yp[:, None]+yp))
            C = np.exp(z-(z.diagonal()[:, None]+z.diagonal())/2)
            assert np.linalg.eigvalsh(C).min() > -1e-9
            pair.append(z)
        kernels.append(pair)
        arms.append(rng.uniform(.1, 1, 3))
        marks.append(rng.normal(size=(2, 3)))
    arms = np.array(arms)
    old, new = np.array(kernels).transpose(1, 0, 2, 3)
    def law(z):
        t = np.exp(z-z.max())*arms[:, :, None]*arms[:, None, :]
        return t/t.sum()
    p, pn = law(old), law(new)
    L = np.exp(new-old)
    assert np.max(abs(new-old)) <= 2*h+1e-10
    w = L/(p*L).sum()
    close(p*w, pn)
    total = 0.
    for coef, F in zip([1.05, -.2], np.array(marks).transpose(1, 0, 2)):
        def mean(P):
            return (P*F[:, :, None]).sum()
        def gram(P):
            return (P*F[:, :, None]*F[:, None, :]).sum()-mean(P)**2
        center = (mean(p)+mean(pn))/2
        inc = 0.
        for P, W, f in zip(p, w, F-center):
            mass = P.sum()
            P = P/mass
            b = (P*W).sum()
            a = (P*f[:, None]).sum()
            g = (P*(W-1)*f[:, None]).sum()
            drift = 2*a*g-(b-1)*a*a+(g-(b-1)*a)**2/b
            rect = 0.
            smooth = 0.
            for x, y, u, v in itertools.product(range(3), repeat=4):
                R = P[x,v]*P[u,y]/(P[x,y]*P[u,v])
                d = W[x,y]*W[u,v]/b
                cross = W[x,v]*W[u,y]/b
                T = (max(d-R*cross, 0)-max(1-R, 0))/2
                assert abs(T) <= np.sinh(12*h)+1e-10
                rect += P[x,y]*P[u,v]*T*(f[x]-f[u])*(f[y]-f[v])
                smooth += P[x,y]*P[u,v]*((d-1)-R*(cross-1))/(2*(1+R))*(f[x]-f[u])*(f[y]-f[v])
            close(smooth, rect)
            inc += mass*(drift+rect)
        close(inc, gram(pn)-gram(p))
        total += coef*inc
    return total


if __name__ == "__main__":
    local()
    rng = np.random.default_rng(12809)
    for beta in (1., 4., 12.):
        results = [trial(rng, beta, s, h) for s, h in
                   [(0., .5), (beta-.25, .25), (beta-.001, .001), (beta, 0.)]
                   for _ in range(20)]
        assert min(results) < -1e-6 and max(results) > 1e-6
        print(beta, "80 normalized paired trials PASS", min(results), max(results), flush=True)
