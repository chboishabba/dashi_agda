"""SU(2) single-link conditional variance for TG106 PF3 and PF5.

Kenneth G. Wilson, Confinement of quarks, DOI 10.1103/PhysRevD.10.2445.
The stationary six-staple conditional law is the one used in
Docs/physics/YMClayP408PerronFlux20261213.md (PF3). The variance bounds
below are DASHI deductions. This script checks their algebra and compares
with direct conditional integration, not a four-dimensional gap test.
"""
import sympy as s
import mpmath as mp

z, t, q = s.symbols("z t q", real=True)
J = 3*z - t*(1-z**2)


def moments(n, tilt, mean):
    """E z^j under exp(t z) sqrt(1-z^2) dz, including the Haar limit."""
    result = [s.S.One, mean if tilt != 0 else s.S.Zero]
    for j in range(1, n):
        # Integrate the derivative of z^k (1-z²)^(3/2) exp(t z).
        # k = j for Haar, k = j-1 otherwise.
        if tilt == 0:
            result.append(j*result[j-1]/(j+3))
        else:
            prior = (j-1)*result[j-2] if j > 1 else 0
            result.append(result[j-1] + (prior - (j+2)*result[j])/tilt)
    return result[:n+1]


def exact():
    # q is the transverse variance. E J = 0 gives E z = tq.
    mu = moments(12, t, t*q)
    haar = moments(12, 0, 0)
    for j, moment in enumerate(haar):
        assert moment == (0 if j % 2 else s.catalan(j//2)/4**(j//2))

    def avg(expr):
        return s.cancel(sum(a*mu[j] for (j,), a in s.Poly(expr, z).terms()))

    for j in range(11):
        assert avg(J*z**j - (1-z**2)*s.diff(z**j, z)) == 0
    assert avg(z*J) == 3*q
    assert avg(J**2) == 6-15*q
    assert avg(z**2) == 1-3*q

    # Cauchy with J. 0 < q <= 1/4 by positive association of z²
    # with cosh(t z) under Haar. From 3 E z² = E[(1+t z)(1-z²)]
    # we have q >= 1/(4+t). Check both signs after clearing factors.
    lower = 3/((4+t)*(3+2*t))
    witness = 3*q**2/(2-5*q)
    assert s.cancel(witness - lower -
                    3*(q-1/(4+t))*(2*q*(4+t)+2-5*q) /
                    ((2-5*q)*(3+2*t))) == 0
    assert s.cancel(1/(4+t) - lower - 2*t/((4+t)*(3+2*t))) == 0
    # For r=t(1-z), density w ∝ exp(-r) sqrt(r(2t-r)).
    # (rw)'/w = 3/2-r-h. Thus Var r = E r - Cov(r,h) <= E r <= 3/2.
    r, u = s.symbols("r u", positive=True)
    h = r/(2*(2*t-r))
    w = s.exp(-r)*s.sqrt(r*(2*t-r))
    assert s.simplify(s.diff(r*w, r)/w - (s.Rational(3, 2)-r-h)) == 0
    assert s.cancel((r-u)*(h-h.subs(r, u)) -
                    t*(r-u)**2/((2*t-r)*(2*t-u))) == 0
    assert s.limit(t**2*lower, t, s.oo) == s.Rational(3, 2)
    assert s.limit(t/(4+t), t, s.oo) == 1


def integrate(tilt):
    # Shift the exponent for stability. One transverse coordinate has
    # conditional variance (1-z²)/3 by rotation of the orthogonal S².
    with mp.workdps(65):
        a = mp.mpf(tilt)

        def raw(j):
            return mp.quad(lambda x: x**j*mp.sqrt(1-x*x)*mp.exp(a*(x-1)),
                           [-1, 0, 1])

        norm = raw(0)
        direct = [raw(j)/norm for j in range(1, 7)]
        predictions = moments(6, a, direct[0])
        for j, obs in enumerate(direct, 1):
            assert abs(obs - predictions[j]) < mp.mpf("1e-40")
        axial = direct[1] - direct[0]**2
        transverse = (1-direct[1])/3
        tol = mp.mpf("1e-50")
        assert transverse + tol >= 1/(4+a)
        assert axial + tol >= 3*transverse**2/(2-5*transverse)
        assert a**2*axial <= mp.mpf("1.5") + tol
        assert a*transverse <= 1 + tol
        for i in range(-8, 9):
            c = mp.mpf(i)/8
            variance = c*c*axial + (1-c*c)*transverse
            assert variance + tol >= (1-c*c + 3*c*c/(3+2*a))/(4+a)


if __name__ == "__main__":
    exact()
    tilts = ("0", "0.001", "0.5", "1", "4", "20", "100", "600")
    for value in tilts:
        integrate(value)
    print("SU(2) score and variance identities passed, 8 tilts × 17 axes")
