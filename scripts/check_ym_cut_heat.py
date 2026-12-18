"""TG130 CH1–6. See Docs/physics/YMClayP408CutHeat20261214.md.
Common heat-flow background Klartag and Ordentlich arXiv:2406.03427.
Two Abelian squares sharing an edge, reflected binary arms. Channel controls only.
"""
import numpy as np
import sympy as sp


def symbolic():
    p, f, dp, df, d2p, d2f = sp.symbols("p f dp df d2p d2f")
    # Integrated derivative after one integration by parts.
    assert sp.expand(-2*df*(dp*f+p*df)+2*f*df*dp+2*p*df**2) == 0
    # Quotient evolution.
    assert sp.cancel((d2p*f+2*dp*df+p*d2f-f*d2p)/p-d2f-2*dp*df/p) == 0
    a, d = sp.symbols("a d")
    bound = (a*a+d*d)**2-a**4-6*a*a*d*d/16-4*a*d**3/64-d**4/256
    assert sp.expand(bound-d*d*(sp.Rational(13,8)*a*a-a*d/16+
                                sp.Rational(255,256)*d*d)) == 0
    assert 4*13*255 > 8
    print("CH2 and CH5 polynomial identities PASS", flush=True)


def grid(size):
    incidence = np.array([[1,1,1,1,0,0,0], [0,0,0,-1,1,1,1]])
    # Vertex gradient annihilates both oriented loops.
    vertices = np.zeros((6, 7))
    for i, (u, v) in enumerate([(0,1),(1,2),(2,3),(3,0),(3,4),(4,5),(5,0)]):
        vertices[u,i], vertices[v,i] = 1, -1
    assert not (vertices@incidence.T).any()
    x, y = np.meshgrid(*([np.arange(size)*2*np.pi/size]*2), indexing="ij")
    l, m = np.meshgrid(*([np.fft.fftfreq(size)*size]*2), indexing="ij")
    freq = 4*l*l+4*m*m-2*l*m
    def inner(a, b):
        return (4*a[0]*b[0]+4*a[1]*b[1]-a[0]*b[1]-a[1]*b[0]).mean()
    def check(a, b):
        np.testing.assert_allclose(a, b, atol=3e-10, rtol=2e-8)
    mixed = []
    for sign in [-1, 1]:
        for beta in [.2, .8, 1.6]:
            for field in [.1, .6]:
                # Two independent arms conditional on the cut. The arm spin
                # probability is proportional to exp(spin * potential).
                potential = field+.55*np.cos(x)-.35*np.sin(y)
                p = np.exp(sign*beta*(np.cos(x)+np.sin(y)))*np.cosh(potential)**2
                p /= p.mean()
                f = np.tanh(potential)
                f -= (p*f).mean()
                direct = np.array([-.55*np.sin(x), -.35*np.cos(y)]) / np.cosh(potential)**2
                score = sign*beta*np.array([-np.sin(x),np.cos(y)]) + 2*np.tanh(
                    potential)*np.array([-.55*np.sin(x), -.35*np.cos(y)])
                n0 = (p*f*f).mean()
                prev = n0
                for t in [0., .001, .02, .1, .4, 1., 2.]:
                    multiplier = np.exp(-t*freq)
                    def evolve(a, op=1):
                        return np.fft.ifft2(np.fft.fft2(a)*multiplier*op).real
                    pt, ht = evolve(p), evolve(p*f)
                    ft = ht/pt
                    grad = (evolve(p*f, 1j*np.array([l,m])) -
                            ft*evolve(p, 1j*np.array([l,m])))/pt
                    first = evolve(p*direct)/pt
                    second = (evolve(p*score*f)-ft*evolve(p*score))/pt
                    check(grad, first+second)
                    j = inner(pt*grad, grad)
                    check(-2*j, (2*ft*evolve(p*f,-freq)-ft**2*evolve(p,-freq)).mean())
                    mix = inner(pt*first, second)
                    mixed.append(mix)
                    check(j, inner(pt*first, first)+2*mix+inner(pt*second,second))
                    n = (pt*ft**2).mean()
                    assert 0 <= n <= prev+1e-12
                    prev = n
                    if t == 2.:
                        # The four fundamental modes of the two squares.
                        coef = np.fft.fft2(p*f)/size**2
                        check(n, np.exp(-8*t)*(abs(coef[np.isclose(freq,4)])**2).sum())
    assert min(mixed) < -1e-4 < 0 < 1e-4 < max(mixed)
    print(size, "84 coupled observations PASS, mixed extrema", min(mixed), max(mixed),
          flush=True)
    return mixed


if __name__ == "__main__":
    symbolic()
    np.testing.assert_allclose(grid(65), grid(97), atol=1e-11)


def square_gram():
    # Exact character series up to degree 12, Haar semicircle quadrature.
    # The independent square product is a control, not a lattice factorization.
    from scipy.special import roots_chebyu, eval_chebyu
    nodes, weights = roots_chebyu(96)
    weights *= 2/np.pi
    errors = []
    for count in [10**2, 10**3, 10**4, 10**5]:
        beta = np.log(count)
        z4 = beta/np.sqrt(count)
        def density(deficit):
            return sum(z4**(l*(l+2)/3)*eval_chebyu(l, 1-deficit)*eval_chebyu(l, nodes)
                       for l in range(13))
        ref, x, u = (density(k/beta) for k in [0., .2, .4])
        assert min(ref) > 0
        for r in [ref, x, u]:
            np.testing.assert_allclose(weights@r, 1., atol=1e-13, rtol=0)
        excess = weights@((x-ref)*(u-ref)/ref)
        errors.append(abs(count*np.log1p(excess)-4*.2*.4))
    print("CH10 disjoint SU(2) square log Gram errors", errors, flush=True)
    assert all(a>b for a,b in zip(errors, errors[1:])) and errors[-1]<.01


if __name__ == "__main__":
    square_gram()
