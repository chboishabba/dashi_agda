"""OSR1–8 controls. See Docs/physics/YMClayP408OddSlabResponse20261216.md.
Johl Brown / DASHI, ChatGPT-assisted. Run with --plot PATH for the figure.
"""
import argparse
from itertools import product
import math
import numpy as np
import sympy as sp


def swap():
    u, v = sp.symbols("u v")
    spin = sp.diag(1, -1)
    eye = sp.eye(2)
    kron = sp.kronecker_product
    flip = sp.eye(4).elementary_row_op("n<->m", row1=1, row2=2)
    even, odd = (sp.eye(4)+flip)/2, (sp.eye(4)-flip)/2
    mark = kron(spin, eye)-kron(eye, spin)

    def arc(x):
        return sp.Matrix([[1+x, 1-x], [1-x, 1+x]])/2

    def oriented(x, y):
        a, b = arc(x), arc(y)
        return sp.trace(mark*kron(a, a)*odd*mark*kron(b, b)*even)/(2*sp.trace(a*b)**2)

    f = oriented(u, v)
    assert sp.cancel(f-u*(1+v*v)/(1+u*v)**2) == 0
    assert sp.cancel(f+f.xreplace({u:v, v:u})-(u+v)/(1+u*v)) == 0
    # Noncommuting exterior, complex score, arbitrary block insertions.
    a, b, c, d = [sp.Matrix(x) for x in (
        [[1, 3], [2, 2]], [[2, sp.I], [-sp.I, 1]],
        [[1, 4], [1, 3]], [[5, 2], [1, 1]])]
    h, j = spin*a, c*spin
    df, dh = kron(h, a)-kron(a, h), kron(j, c)-kron(c, j)
    z = sp.trace(a*b*c*d)
    terms = [sp.trace(df*kron(b, b)*p*dh*kron(d, d)*q)/2
             for p, q in ((even, odd), (odd, even))]
    assert sp.expand(sum(terms)-z*sp.trace(h*b*j*d)+sp.trace(h*b*c*d)*sp.trace(a*b*j*d)) == 0
    assert sp.Rational(9, 8)**4 < 4*sp.Rational(7, 8)**2
    for k in range(2, 11):
        delta = sp.Rational(1, 5*k*k)
        on = 1-sp.Rational(1, k*k)
        def response(x):
            return x*(1+on**2)/(1+x*on)**2
        total = sum((-1)**sum(mask)*response(delta**sum(mask)*on**(k-sum(mask)))
                    for mask in product([0, 1], repeat=k))
        assert abs(total-response(on**k)) <= 4*((1+delta)**k-1)
    print("PASS signed swap, two orientations, complex exterior, 9 subset sums", flush=True)


def rotations():
    rng = np.random.default_rng(1589)
    def unit():
        x = rng.normal(size=4)
        return x/np.linalg.norm(x)
    def frame(u):
        a, b, c, d = u
        return np.array([[-b,a,-d,c], [-c,d,a,-b], [-d,-c,b,a]])
    for k in range(512):
        u, v, d, e = [unit() for _ in range(4)]
        o = np.linalg.qr(rng.normal(size=(4,4)))[0]
        if k % 2:
            o[:, 0] *= -1
        if k % 3 == 0:
            d, e = -o@v, -o.T@u  # both first variations vanish
        mixed = frame(u)@o@frame(v).T
        assert abs((mixed**2).sum()-2-(u@o@v)**2) < 1e-13
        i, j = np.unravel_index(abs(mixed).argmax(), (3,3))
        def f(x,y):
            return x@o@y+d@x+e@y
        for t in (.1, .01, .001):
            x = math.cos(t)*u+math.sin(t)*frame(u)[i]
            y = math.cos(t)*v+math.sin(t)*frame(v)[j]
            diff = f(x,y)-f(u,y)-f(x,v)+f(u,v)
            assert abs(diff-(x-u)@o@(y-v)) < 4e-15
            assert .35*t*t < abs(diff) <= t*t
    t = sp.symbols("t")
    for j in range(2, 11):
        def fd(f):
            return sum((-1)**(j-1-i)*sp.binomial(j-1,i)*(f(t,i*t)-f(0,i*t))
                       for i in range(j))
        assert sp.expand(fd(lambda x,y:(x+y)**j+x**5-y**6)-sp.factorial(j)*t**j) == 0
    print("PASS 1536 quaternion rectangles, orders 2–10", flush=True)


def staple():
    z, beta = sp.symbols("z beta", positive=True)
    d = sum((beta**2*z/4)**k/(sp.factorial(k)*sp.factorial(k+1)) for k in range(10))
    f = 2*sp.diff(d, z)/(beta*d)
    assert f.subs(z, 0) == beta/4
    assert sp.expand(z*sp.diff(d,z,2)+2*sp.diff(d,z)-beta**2*d/4).coeff(z, 8) == 0
    theta = np.pi*np.arange(1, 513)/513
    x, weight = np.cos(theta), 2*np.sin(theta)**2/513
    for b in [1., 3., 8., 16.]:
        for length in [.001, 1., 3., 6.]:
            a = b*length
            p = weight*np.exp(a*x)
            terms = [1.]
            for k in range(1, 180):
                terms.append(terms[-1]*a*a/(4*k*(k+1)))
            mean = sum(2*k*v for k,v in enumerate(terms))/(a*sum(terms))
            assert abs(mean-p@x/p.sum()) < 1e-13
    print("PASS staple derivative and 16 sphere quadratures", flush=True)


def controls(path):
    # Haar SU(2) isolated trace: Chebyshev second-kind quadrature.
    theta = np.pi*np.arange(1, 513)/513
    x, weight = np.cos(theta), 2*np.sin(theta)**2/513
    def g(s):
        return np.log(weight@np.exp(s*x))
    beta = 8
    p = weight*np.exp(beta*x-g(beta))
    var = p@(x-p@x)**2
    assert abs(g(0)) < 1e-14 and var > 0
    volumes = 2**np.arange(4, 17)
    errors = []
    for n in volumes:
        xi = 1/math.sqrt(n*var)
        cf = (p@np.exp(1j*xi*(x-p@x)))**n
        errors.append(abs(cf-math.exp(-.5)))
        assert errors[-1] < 1/math.sqrt(n)
    assert errors[-1] < errors[0]/40
    assert abs(p@np.exp((-beta*x+g(beta))/2)-np.exp(g(beta/2)-g(beta)/2)) < 1e-13
    print("PASS independent Haar trace control, scaled variance %.6f, central errors %.6g to %.6g"
          % (beta**2*var, errors[0], errors[-1]), flush=True)
    if path:
        import matplotlib.pyplot as plt
        fig, ax = plt.subplots(1, 2, figsize=(9, 3.6), layout="constrained")
        ax[0].plot(volumes, volumes*(2*g(beta/2)-g(beta))/math.log(10), "o-", color="#16578d")
        ax[0].set(xscale="log", ylabel="log₁₀ affinity", title="Anchor and physical tilt separate")
        ax[1].loglog(volumes, errors, "o-", color="#a74214")
        ax[1].loglog(volumes, errors[0]*np.sqrt(volumes[0]/volumes), "--", color="black", label="inverse square root")
        ax[1].set(ylabel="Absolute error at one scaled frequency", title="Central Gaussian error decreases")
        ax[1].legend()
        for axis in ax:
            axis.set_xlabel("Independent traces per copy")
            axis.grid(alpha=.2)
        fig.suptitle("SU(2) Haar trace control at β = 8   ·   independent product only")
        fig.savefig(path, dpi=110)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--plot")
    args = parser.parse_args()
    swap()
    rotations()
    staple()
    controls(args.plot)
