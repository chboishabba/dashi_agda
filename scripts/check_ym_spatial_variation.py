"""DASHI spatial Fourier variation control for the TG106 PF4–5 exception.

See Docs/physics/YMClayP408PerronFlux20261213.md at b678a7bda.
Finite periodic transfer examples and separable mixtures only. In particular
the product test does not infer a product structure for a Wilson covariance.
"""
from itertools import product

from sympy import I, Matrix, Rational, cos, diag, pi, simplify, sin


def covariance(t, mark, n, slab, stride=2):
    """Sample a periodic path at unit or double spacing, including contact."""
    assert n >= 2 and n % 2 == 0
    assert min(t) > 0 and t.is_positive_definite and t == t.T
    assert stride in (1, 2)
    period = stride*n
    powers = [t**j for j in range(period + 1)]
    z = powers[-1].trace()
    if slab:
        assert mark == mark.T
        width = 1
        insert = t.multiply_elementwise(mark)
        square = insert.multiply_elementwise(mark)
    else:
        width = 0
        insert = diag(*mark)
        square = insert**2
    tail = powers[period - width]
    mean = (insert * tail).trace() / z
    # At contact the two observations share the entire random mark.
    c = [(square * tail).trace() / z - mean**2]
    b = insert - mean * powers[width]
    for m in range(1, n):
        left, right = powers[stride*m - width], powers[stride*(n-m) - width]
        c.append((b * left * b.T * right).trace() / z)
    return c


def multiplier(n, k):
    # The zero mode receives only the direct n*c[0] estimate.
    return n if k == 0 else 1 / sin(pi*k/n)


def check_axis(c):
    n = len(c)
    assert c[1:] == c[:0:-1] and min(c) >= 0 and max(c) == c[0]
    assert all(c[j]**2 <= c[j-1]*c[j+1] for j in range(1, n-1))
    variation = sum(abs(v - c[j-1]) for j, v in enumerate(c))
    assert variation == 2*(c[0] - c[n//2]) <= 2*c[0]
    spectrum = []
    for k in range(n):
        value = sum(v*cos(2*pi*k*j/n) for j, v in enumerate(c))
        assert value >= 0
        assert simplify(c[0]*multiplier(n, k) - value) >= 0
        if k:
            assert simplify(variation - 2*sin(pi*k/n)*value) >= 0
        spectrum.append(value)
    return spectrum


def check_orientations(t, edge, stride):
    """Polarize two symmetric slabs, then change to a complex mark basis."""
    n = 6
    other = Matrix([[1, 0, -2], [0, 3, 2], [-2, 2, 1]])
    a, b, total = [covariance(t, u, n, True, stride)
                   for u in (edge, other, edge + other)]
    # At stride one the neighboring slabs share a vertex. No extra T.
    if stride == 1:
        insertion = t.multiply_elementwise(edge)
        z = (t**n).trace()
        mean = (insertion * t**(n-1)).trace() / z
        assert a[1] == (insertion**2 * t**(n-2)).trace()/z - mean**2
    change = Matrix([[1, I], [2*I, 1]])
    gram = []
    for x, y, z in zip(a, b, total):
        cross = (z - x - y)/2
        gram.append((change.H * Matrix([[x, cross], [cross, y]]) * change).expand())
    assert gram[0] != gram[0].conjugate()
    for k in range(n):
        spectrum = sum((g*cos(2*pi*k*j/n) for j, g in enumerate(gram)),
                       Matrix.zeros(2))
        assert spectrum == spectrum.H
        assert spectrum.is_positive_semidefinite
        assert (spectrum.trace()*Matrix.eye(2) - spectrum).is_positive_semidefinite
        assert simplify(gram[0].trace()*multiplier(n, k) - spectrum.trace()) >= 0


def check_mixture(axes):
    """Transform a literal grid and compare with the product estimate."""
    sizes = (4, 6, 4)
    indices = list(product(*(range(n) for n in sizes)))
    terms = [(Rational(2, 5), axes[4, True], axes[6, False], axes[4, False]),
             (Rational(3, 5), axes[4, False], axes[6, True], axes[4, True])]
    grid = {(i, j, l): sum(w*a[i]*b[j]*c[l] for w, a, b, c in terms)
            for i, j, l in indices}
    factors = {(n, k, j): cos(2*pi*k*j/n)
               for n in sizes for j in range(n) for k in range(n)}
    for p, q, r in indices:
        # Separate reflection symmetry cancels each sine factor.
        value = sum(v*factors[4, p, i]*factors[6, q, j]*factors[4, r, l]
                    for (i, j, l), v in grid.items())
        upper = grid[0, 0, 0]*multiplier(4, p)*multiplier(6, q)*multiplier(4, r)
        assert value >= 0 and simplify(upper - value) >= 0


if __name__ == "__main__":
    t = Matrix([[5, 2, 1], [2, 7, 3], [1, 3, 6]])
    edge = Matrix([[2, -3, 4], [-3, 0, 1], [4, 1, -2]])
    axes = {}
    for n in (2, 4, 6, 8, 12):
        for slab, mark in [(True, edge), (False, [2, -1, 3])]:
            for stride in (1, 2):
                axes[n, slab] = covariance(t, mark, n, slab, stride)
                check_axis(axes[n, slab])
    for stride in (1, 2):
        check_orientations(t, edge, stride)
    check_mixture(axes)
    # A nearly conserved centered slice mark invalidates a unit zero-mode cap.
    slow = Matrix([[1000, 1], [1, 1000]])
    c = covariance(slow, [1, -1], 12, False)
    assert check_axis(c)[0] > 11*c[0]
    print("PASS: 20 periodic slab/slice laws, 12 complex Gram modes, 96 mixed-grid modes, zero-mode guard")
