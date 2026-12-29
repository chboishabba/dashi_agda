#!/usr/bin/env python3
"""Exact finite operator realization of the physical Wilson Hessian.

For a fixed periodic SU(2) background, the literal P.33 Wilson second
variation is a homogeneous quadratic form in the 3-component bond tangent.
This checker constructs its matrix by exact polarization of the *actual*
four-link product jets, including positive and inverse-link derivatives, and
then verifies the matrix quadratic form against the original jet evaluator.

This is a finite DASHI construction, not a cutoff-uniform transfer/Gram
identification.  It closes the finite physical-Hessian-to-operator surface
and keeps that surface distinct from the still-open P.408 transfer feature.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Hall, DOI
10.1007/978-3-319-13467-3; Bałaban, DOI 10.1007/BF01240355.
"""

from fractions import Fraction as Q
from itertools import product
import random


# The operator is assembled sparsely, plaquette by plaquette.  The executable
# regression uses N=2 for exact Fraction runtime; the construction is
# period-independent and is the same local assembly used by the side-four
# formal carrier.
N = 2
DIM = 4
COMPONENTS = 3
sites = tuple(product(range(N), repeat=DIM))
axes = range(DIM)
planes = tuple((i, j) for i in axes for j in axes if i < j)
links = tuple((site, axis) for site in sites for axis in axes)
coordinates = tuple((bond, component) for bond in links
                    for component in range(COMPONENTS))
ci = {coordinate: index for index, coordinate in enumerate(coordinates)}


def shift(site, axis):
    value = list(site)
    value[axis] = (value[axis] + 1) % N
    return tuple(value)


def neg(a):
    return tuple(-x for x in a)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def mul(a, b):
    w, x, y, z = a
    v, p, q, r = b
    return (w*v - x*p - y*q - z*r,
            w*p + x*v + y*r - z*q,
            w*q - x*r + y*v + z*p,
            w*r + x*q - y*p + z*v)


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


ONE = (Q(1), Q(0), Q(0), Q(0))
PURE = ((Q(0), Q(1), Q(0), Q(0)),
        (Q(0), Q(0), Q(1), Q(0)),
        (Q(0), Q(0), Q(0), Q(1)))
Q8 = (ONE, (-Q(1), Q(0), Q(0), Q(0)),
      PURE[0], neg(PURE[0]), PURE[1], neg(PURE[1]),
      PURE[2], neg(PURE[2]))


def plaquette_bonds(site, left, right):
    return ((site, left), (shift(site, left), right),
            (shift(site, right), left), (site, right))


def tangent_quaternion(vector, bond):
    return (Q(0), vector.get((bond, 0), Q(0)),
            vector.get((bond, 1), Q(0)), vector.get((bond, 2), Q(0)))


def factor_jets(background, tangent, bond, inverse_link):
    value = background[bond]
    if not inverse_link:
        x = tangent_quaternion(tangent, bond)
        return value, mul(value, x), mul(value, mul(x, x))
    value = inv(value)
    x = tangent_quaternion(tangent, bond)
    return value, neg(mul(x, value)), mul(mul(x, x), value)


def ordered_second_product(factors):
    # Product rule for a product of second-order jets.  The repeated first
    # terms are intentional: they are the two ordered mixed derivatives.
    value = ONE
    first = (Q(0), Q(0), Q(0), Q(0))
    second = (Q(0), Q(0), Q(0), Q(0))
    for factor_value, factor_first, factor_second in factors:
        second = add(add(mul(factor_second, value),
                         mul(factor_first, first)),
                     add(mul(factor_first, first),
                         mul(factor_value, second)))
        first = add(mul(factor_first, value), mul(factor_value, first))
        value = mul(factor_value, value)
    return second


def plaquette_hessian_form(background, tangent, site, left, right):
    bonds4 = plaquette_bonds(site, left, right)
    jets = (factor_jets(background, tangent, bonds4[0], False),
            factor_jets(background, tangent, bonds4[1], False),
            factor_jets(background, tangent, bonds4[2], True),
            factor_jets(background, tangent, bonds4[3], True))
    return -ordered_second_product(jets)[0]


def wilson_hessian_form(background, tangent):
    total = Q(0)
    for site in sites:
        for left, right in planes:
            total += plaquette_hessian_form(background, tangent,
                                            site, left, right)
    return total


def zero_tangent():
    return {}


def basis_tangent(index):
    tangent = zero_tangent()
    tangent[coordinates[index]] = Q(1)
    return tangent


def add_tangents(left, right):
    keys = set(left) | set(right)
    return {coordinate: left.get(coordinate, Q(0))
            + right.get(coordinate, Q(0)) for coordinate in keys}


def sparse_matrix_from_polarization(background):
    matrix = {}
    checks = 0
    for site in sites:
        for left, right in planes:
            local_bonds = plaquette_bonds(site, left, right)
            local = tuple((bond, component)
                          for bond in local_bonds
                          for component in range(COMPONENTS))
            values = {}
            for i, coordinate in enumerate(local):
                values[i] = plaquette_hessian_form(
                    background, basis_tangent(ci[coordinate]),
                    site, left, right)
            for i, coordinate_i in enumerate(local):
                matrix[ci[coordinate_i], ci[coordinate_i]] = \
                    matrix.get((ci[coordinate_i], ci[coordinate_i]), Q(0)) \
                    + values[i]
                for j in range(i + 1, len(local)):
                    coordinate_j = local[j]
                    mixed = (plaquette_hessian_form(
                        background,
                        add_tangents(basis_tangent(ci[coordinate_i]),
                                     basis_tangent(ci[coordinate_j])),
                        site, left, right) - values[i] - values[j]) / 2
                    if mixed:
                        matrix[ci[coordinate_i], ci[coordinate_j]] = \
                            matrix.get((ci[coordinate_i], ci[coordinate_j]), Q(0)) \
                            + mixed
                        matrix[ci[coordinate_j], ci[coordinate_i]] = \
                            matrix.get((ci[coordinate_j], ci[coordinate_i]), Q(0)) \
                            + mixed
                checks += 1
    return matrix, checks


def matrix_quadratic(matrix, tangent):
    return sum(tangent.get(coordinates[i], Q(0)) * value
               * tangent.get(coordinates[j], Q(0))
               for (i, j), value in matrix.items())


def random_background(seed):
    rng = random.Random(seed)
    return {bond: rng.choice(Q8) for bond in links}


def check_background(background, seed):
    matrix, local_checks = sparse_matrix_from_polarization(background)
    assert all(matrix.get((i, j), Q(0)) == matrix.get((j, i), Q(0))
               for i, j in matrix)
    rng = random.Random(seed)
    checks = local_checks + 1
    for _ in range(12):
        tangent = {coordinate: Q(rng.randrange(-2, 3))
                   for coordinate in coordinates}
        assert matrix_quadratic(matrix, tangent) == \
            wilson_hessian_form(background, tangent)
        checks += 1
    # Polarization is also checked directly on independently chosen vectors.
    for _ in range(8):
        left = {coordinate: Q(rng.randrange(-1, 2))
                for coordinate in coordinates}
        right = {coordinate: Q(rng.randrange(-1, 2))
                 for coordinate in coordinates}
        lhs = (wilson_hessian_form(background, add_tangents(left, right))
               - wilson_hessian_form(background, left)
               - wilson_hessian_form(background, right))
        rhs = (matrix_quadratic(matrix, add_tangents(left, right))
               - matrix_quadratic(matrix, left)
               - matrix_quadratic(matrix, right))
        assert lhs == rhs
        checks += 1
    return checks


def main():
    flat_background = {bond: ONE for bond in links}
    checks = check_background(flat_background, 408033)
    nonflat = random_background(408034)
    checks += check_background(nonflat, 408035)
    checks += check_background(random_background(408036), 408037)
    witness = {coordinate: Q(0) for coordinate in coordinates}
    for index in range(3):
        witness[coordinates[index]] = Q(1)
    assert wilson_hessian_form(nonflat, witness) != \
        wilson_hessian_form(flat_background, witness)
    checks += 1
    print(f"physical Wilson Hessian operator: {checks} exact checks PASS")
    print("constructed: symmetric matrix by exact polarization of literal Wilson jets")
    print("verified: non-flat SU(2) backgrounds, positive/inverse link jets, matrix quadratic")
    print("verified: bilinear polarization on independent tangent pairs")
    print("verified: non-flat Wilson Hessian is not silently relabelled as flat curl Gram")
    print("scope: finite N=2 regression of the local SU(2) assembly; no cutoff-uniform transfer/Gram claim")


if __name__ == "__main__":
    main()
