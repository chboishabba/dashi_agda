#!/usr/bin/env python3
"""TG172. Remove nonzero transfer frequencies from the W6 covariance cap.

DASHI / Johl Brown, ChatGPT-assisted. See W3–W8 and shared-half comparison,
Docs/physics/YMClayTerminalPeriodicThermalMarkWeld20261207.md.
Transfer background: M. Lüscher, doi:10.1007/BF01614090.
Exact finite tests of the new deduction. These matrices are not Wilson data.
"""
from sympy import Matrix, Rational, diag, eye, simplify, symbols, trace, zeros


def separated_cap(c):
    """Minimize the separated Gram norm at unit zero-frequency response.

    c[j] is the connected short-law covariance at separation T/2-j.
    T must allow all supplied separations. Singular Gram blocks are legal.
    Only exact input is intended.
    """
    if not c or len(c) % 2 != 1:
        raise ValueError("supply correlations c[0] through c[2m]")
    n = len(c) // 2 + 1
    gram = Matrix(n, n, lambda i, j: (c[i+j]+c[abs(i-j)])*Rational(1, 2))
    # T_k(cosh x)=cosh(kx). Use T_k−1 as the zero-at-contact basis.
    e = eye(n)
    basis = Matrix.hstack(e[:, 0], *[e[:, i]-e[:, 0] for i in range(1, n)])
    h = basis.T * gram * basis
    if n == 1:
        return h[0, 0]
    b = h[1:, :1]
    z, params = h[1:, 1:].gauss_jordan_solve(b)
    z = z.subs({p: 0 for p in params})
    return simplify(h[0, 0] - (b.T*z)[0])


def matched(k, h, u, v, b, p, cov, var, q):
    """BC5 in YMClayP408RetainedBridgeAmplification20261210, same T as W6.

    Keep the common factor Z^(-1/2) outside all four matrices.
    """
    assert b > 0 and b % 2 == 0 and min(u, v) >= 0
    half = u+v+2*b
    z = trace(k**(2*half))
    assert k**(2*half) == z*p
    cell = k**b
    x = k**(u+b//2)*(h*cell-cell*h)*k**(v+b//2)
    y = k**u*(cell**2*h+h*cell**2-2*cell*h*cell)*k**v
    j = k**(u+b)*h*k**(v+b)
    z0 = k**half*(trace(p*p)*eye(k.rows)-p)

    def dot(a, b):
        return trace(a.T*b)/z

    d, e, norm = dot(x, x), dot(y, y), dot(j, j)
    assert dot(j, y) == d and dot(j, z0) == cov
    assert dot(y, z0) == 0 and dot(z0, z0) == var
    assert e*(norm*var-cov**2) >= d**2*var
    # The whole equal-energy projection is orthogonal to Y. Its squared
    # norm q is independent of the split because u+v+2b stays constant.
    assert norm >= q and e*(norm-q) >= d**2
    if e:
        assert cov**2 <= var*(norm-d**2/e)
        assert dot(j-d*y/e, j-d*y/e) == norm-d**2/e
    else:
        assert d == 0
    return x, y, j


def check(k, x, period, degree):
    """Compare endpoint swap, exact spectral projection and finite filters."""
    assert k == k.T and k.is_positive_definite and min(k) > 0
    assert x.is_diagonal() and period % 2 == 0 and 4*degree < period
    a = k**period
    p = a / trace(a)
    u = trace(p*p)
    y = x - trace(p*x)*eye(k.rows)
    cov = sum(p[i,i]*p[j,j]*(1-p[i,j]**2/(p[i,i]*p[j,j]))*y[i,i]
              for i in range(k.rows) for j in range(k.rows))
    assert cov == trace(p*(u*eye(k.rows)-p)*y)
    # Check the two magnetic halves in the derivative of 1-tr(P²).
    t = symbols("t")
    h = eye(k.rows) + t*x/2
    tangent = h*k*h
    da = sum((k**i * tangent.diff(t).subs(t, 0) * k**(period-1-i)
              for i in range(period)), zeros(k.rows))
    dp = (da-p*trace(da))/trace(a)
    assert -2*trace(p*dp) == 2*period*cov

    # Include every matrix element inside a repeated eigenvalue block.
    q = 0
    for lam, _, vecs in k.eigenvects():
        v = Matrix.hstack(*vecs)
        projector = v*(v.T*v).inv()*v.T
        q += lam**period * trace(projector*y*projector*y)/trace(a)
    q = simplify(q)
    var = trace(p**3)-u**2
    assert cov**2 <= var*q
    l = period//2
    for b in (2, 4):
        u, v = 0, l-2*b
        left = matched(k, y, u, v, b, p, cov, var, q)
        right = matched(k, y, v, u, b, p, cov, var, q)
        assert right == (-left[0].T, left[1].T, left[2].T)
        if k*x != x*k:
            assert left[1] != zeros(k.rows)
            if u != v:
                assert left[2] != right[2]
    c = [trace(k**(l-j)*y*k**(l+j)*y)/trace(a) for j in range(2*degree+1)]
    caps = [separated_cap(c[:2*m+1]) for m in range(degree+1)]
    assert all(left >= right >= q for left, right in zip(caps, caps[1:]))
    den = c[2]-4*c[1]+3*c[0]
    assert caps[1] == (c[0] if not den else c[0]-2*(c[1]-c[0])**2/den)
    return cov, q, caps


def main():
    k = Matrix([[5, 2], [2, 2]])
    cov, q, caps = check(k, diag(1, -1), 16, 3)
    assert cov < 0 and caps[0] > caps[1] == q > 0
    assert check(k, diag(-1, 1), 16, 3)[0] == -cov
    assert check(k, eye(2), 16, 3)[2] == [0]*4
    # A uniform Perron vector with a repeated excited eigenvalue. A
    # diagonal-only comparison in an arbitrary eigenbasis loses information.
    k3 = eye(3) + Matrix.ones(3, 3)
    cov, q, caps = check(k3, diag(1, -1, 0), 16, 3)
    assert cov == 0 and caps[0] > caps[1] == q > 0
    # Three distinct positive transfer frequencies. Extra degrees beyond
    # their count produce singular normal equations with the same optimum.
    u = Matrix([[1,1,1], [1,-1,0], [1,1,-2]]).T
    k = u*diag(4, Rational(3,2), Rational(1,3))*u.T
    _, q, caps = check(k, diag(1, 0, -1), 20, 4)
    assert caps[0] > caps[1] > caps[2] > caps[3] == caps[4] == q
    T = symbols("T", positive=True)
    assert simplify(2*T*(3*(2*T)**3) - 48*T**4) == 0
    print("TG172 thermal PASS: signed swap derivative, repeated energies, "
          "singular filters, separated caps, BC5 joint projection. Physical crossing open.")


if __name__ == "__main__":
    main()
