"""Quantitative positive and slow controls for the TG141 bridge. No 4D claim.

Wilson, Phys. Rev. D 10 (1974), DOI 10.1103/PhysRevD.10.2445.
DLMF §10.29 https://dlmf.nist.gov/10.29 (Bessel recurrence).
DASHI, Docs/physics/YMClayTerminalPeriodicThermalMarkWeld20261207.md E1–2
(electric coefficients and Riccati comparison), and
Docs/physics/YMClayP408OverlapLoopGram20261214.md OG1–3.
DASHI extension: dyadic sector estimate and finite-period interval checks.

On the 1+1 dimensional SU(2) Wilson cylinder, close time at period 2L.
Gauge integration around the N-link spatial circle leaves one class function
per character χ_j. There are no spatial plaquettes. Each link contributes
I_{j+1}(β)/I_1(β), by E1. Multiplication by χ_1 couples neighbours with
coefficient one by the sine addition formula, with χ_{-1}=0.
Write m_n=I_{n+1}/I_n, z_n=-log m_n, λ_j=(m_1 ... m_j)^N,
q_j=(λ_{j+1}/λ_j)^b, x=Nb/β. With W_j=λ_j^{2u}λ_{j+1}^{2v}+λ_j^{2v}λ_{j+1}^{2u}, OG1 gives
    Z D_j = W_j λ_j^{4b} q_j (1-q_j)^2,
    Z E_j = W_j λ_j^{4b} (1-q_j)^4
where here j indexes the pair of character sectors. Z cancels only after
summing. By E2, (n+1/2)/β ≤ sinh z_n ≤ (n+1)/β and m_n decreases in n.
Indeed βm_n'/m_n=2β sinh z_n-(2n+1) lies in [0,1].
Thus f(q_0) ≤ E/D, f(q)=(1-q)^2/q. This lower bound holds for any
insertion with finite contrasts and D>0. Each off-diagonal pair has a
ratio of eigenvalues of K^b equal to a product of q_j, hence at most q_0
in decreasing order, and diagonal pairs drop out. Only the upper bounds
below specialize to χ_1. For j≥i, concavity of asinh
and 1-exp(-t) gives
    (1-q_j)/(1-q_i) ≤ z_{j+1}/z_{i+1} ≤ (2j+4)/(2i+3).
Also 1-q_j≤x(j+2), 1/q_i≥1+(i+3/2)x by sinh(kz)≥k sinh z.
For j=2i or 2i+1 and i≥1 the ratio above is ≤2, W_j≤W_i,
(λ_j/λ_i)^b≤q_i^i. Therefore
    E_j/D_i ≤ 4x²(2i+3)² q_i^{4i-1} ≤ (40/3)x
by Bernoulli and the polynomial verified below. E_1/D_0≤36x² q_0³≤8x.
All sums converge by λ_j≤m_1^{Nj}. Hence, with any nonnegative pads,
    f(q_0) ≤ E/D ≤ f(q_0)+(80/3)x.
For long pads, use (1-q_j)/(1-q_0)≤2^j for j≥1 and
W_j/W_0 ≤ m_1^{2N(u+v)j}. The geometric bound is E/D≤f(q_0)/(1-r)
if r=16m_1^{2N(u+v)}<1. No limit interchange is needed.
Finally (3x/2)² ≤ f(q_0) ≤ 4 sinh²(x) by b even and z_1≤2/β.
A slow control needs x→0. Fixed physical circle and time with N,b of
order 1/a and β of order 1/a² instead have a positive lower bound.
This tests a winding mark and does not settle a fixed 4D local smear.
"""

from fractions import Fraction as F

import sympy as sp


def symbolic():
    t, c, d, l, h = sp.symbols("t c d l h", positive=True)
    # c,d are the two eigenvalues raised to b. l,h are the outer pads.
    q = d / c
    assert sp.cancel(l*h*c*d*(c-d)**2 - l*h*c**4*q*(1-q)**2) == 0
    assert sp.cancel(l*h*(c-d)**4 - l*h*c**4*(1-q)**4) == 0
    # Nonnegative coefficients on t=i-1≥0 prove the Bernoulli step.
    i = t + 1
    assert sp.expand(10*(4*i-1)*(i+F(3, 2))-3*(2*i+3)**2) == 28*t**2+70*t
    # E_1/D_0 uses (1+3x/2)^3 ≥ 9x/2.
    assert sp.expand((1+3*t/2)**3 - 9*t/2) == 1+27*t**2/4+27*t**3/8
    # (2j+4)/3≤2^j for j≥1, base j=1 and induction step.
    assert (2*1+4) == 3*2 and sp.expand(2*(2*t+4)-(2*(t+1)+4)) == 2*t+2
    # Independently compare an unequal-pad matrix trace with the pair sum.
    K = sp.diag(1, sp.Rational(3, 4), sp.Rational(1, 3), sp.Rational(1, 9))
    H = sp.Matrix(4, 4, lambda i, j: int(abs(i-j) == 1))
    for u, v, b in ((0, 0, 2), (1, 4, 2), (4, 1, 2), (3, 3, 4)):
        T = K**b
        X = K**(u+b//2)*(H*T-T*H)*K**(v+b//2)
        Y = K**u*(T**2*H+H*T**2-2*T*H*T)*K**v
        D = E = 0
        for j in range(3):
            a, c = K[j, j], K[j+1, j+1]
            q = (c/a)**b
            w = (a**(2*u)*c**(2*v)+a**(2*v)*c**(2*u))*a**(4*b)
            D += w*q*(1-q)**2
            E += w*(1-q)**4
        assert (X.T*X).trace() == D and (Y.T*Y).trace() == E
    # Trace adjacency including the bottom sector via Laurent polynomials.
    def chi(j):
        return sum(t**(j-2*k) for k in range(j+1))
    for j in range(12):
        assert sp.expand(chi(1)*chi(j)-chi(j+1)-chi(j-1)) == 0


# Round outwards to dyadic rationals so huge powers never require huge
# denominators. Every bound and comparison below uses integer arithmetic.
SCALE = 1 << 120


def rounded(value, upper):
    n, d = value.numerator * SCALE, value.denominator
    return F(-(-n // d) if upper else n // d, SCALE)


def power(a, n, upper):
    p = F(1)
    while n:
        if n & 1:
            p = rounded(p*a, upper)
        n //= 2
        a = rounded(a*a, upper)
    return p


def bessel_boxes(beta, depth):
    # Start from 0<m_{depth+1}<1. The recurrence reverses endpoints.
    lo, hi = F(0), F(1)
    boxes = {}
    for n in range(depth, 0, -1):
        lo, hi = (rounded(beta / (2*(n+1)+beta*hi), False),
                  min(F(1), rounded(beta / (2*(n+1)+beta*lo), True)))
        assert 0 < lo <= hi <= 1
        boxes[n] = lo, hi
    return boxes


def sector(a, c, q, other_q, b, u, v, upper):
    # a=λ_j, c=λ_{j+1}. Reverse endpoints in 1-q only.
    w = (power(a, 2*u, upper)*power(c, 2*v, upper)
         + power(a, 2*v, upper)*power(c, 2*u, upper))
    weight = w*power(a, 4*b, upper)
    return weight*q*(1-other_q)**2, weight*(1-other_q)**4


def enclosure(beta, N, b, u, v):
    assert beta > 0 and N >= 1 and b > 0 and b % 2 == 0 and min(u, v) >= 0
    x = F(N*b, beta)
    # Increase depth until *both* recurrence and sector errors are small.
    for J in (8, 16, 32, 64, 128, 256, 512, 1024):
        boxes = bessel_boxes(F(beta), 4*J)
        lam = [F(1), F(1)]
        D, E, Q = [F(0), F(0)], [F(0), F(0)], []
        for j in range(J):
            ratios = boxes[j+1]
            q = [power(ratios[k], N*b, k) for k in (0, 1)]
            Q.append(q)
            for k in (0, 1):
                c = rounded(lam[k]*power(ratios[k], N, k), k)
                d, e = sector(lam[k], c, q[k], q[1-k], b, u, v, k)
                D[k] += d
                E[k] += e
                lam[k] = c
        # Every omitted term ≤2 λ_j^{2L}; successive λ ratios decrease.
        L = u+v+2*b
        ratio = power(boxes[J+1][1], 2*N*L, True)
        if ratio >= 1 or D[0] == 0 or Q[0][0] == 0:
            continue
        tail = 2*power(lam[1], 2*L, True)/(1-ratio)
        low, high = E[0]/(D[1]+tail), (E[1]+tail)/D[0]
        if high-low > low/F(10**12):
            continue
        qlo, qhi = Q[0]
        fmin, fmax = (1-qhi)**2/qhi, (1-qlo)**2/qlo
        assert (3*x/2)**2 <= fmin <= fmax <= high
        assert high <= fmin + 80*x/3
        r = 16*power(boxes[1][1], 2*N*(u+v), True)
        if r < 1:
            assert low <= fmax/(1-r)
        return low, high, J
    raise ArithmeticError("increase precision or recurrence depth")


def main():
    symbolic()
    for b in (2, 4, 8, 16, 32):
        # Keep b/N fixed. Compare a fixed area coupling to a vanishing one.
        for beta in (b**2, b**3):
            for u, v in ((0, 0), (b, 2*b), (4*beta//b, 4*beta//b)):
                low, high, J = enclosure(beta, b, b, u, v)
                print(f"N=b={b}, beta={beta}, pads={u},{v}, J={J}, "
                      f"E/D ≈ {float(low):.10g} (relative width < 1e-12)")
                if beta == b**2:
                    assert low > 2
                elif u == 4*beta//b:
                    assert high < F(10, b*b)
    print("PASS symbolic identities and 30 rational enclosures with infinite tails")


if __name__ == "__main__":
    main()
