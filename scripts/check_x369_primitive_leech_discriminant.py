"""Classify the primitive punctured-X369 Leech sector.

This checker consumes the already-certified rank-six ``3·std`` intertwiner
and its primitive closure.  It records only invariants that are proved by the
finite Construction-A membership predicate:

* the primitive Gram matrix and Smith invariants of ``L*/L``;
* the exact discriminant quadratic form ``q([x]) = xᵀG⁻¹x (mod 2Z)``;
* the induced action of the existing ``W_L`` and ``S_L`` actors on the
  discriminant coordinates;
* the complete norm-four shell inside this rank-six sublattice.

The script deliberately does not assign a catalogue name without a supplied
isometry certificate.  In particular, min norm and determinant alone do not
identify a lattice up to isometry.
"""

from collections import Counter
from itertools import combinations
from math import gcd

from sympy import Matrix, eye
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

from scripts.check_x369_punctured_standard_wl_intertwiner import (
    explicit_intertwiner,
    primitive_closure,
    source_matrices,
    source_sector_actions,
    target_actor,
)
from scripts.check_x369_concrete_leech_golay_glue import minimum_vectors


def _integer_rows(matrix):
    """Return rational rows as integer numerators plus common denominators."""
    rows = []
    for i in range(matrix.rows):
        row = list(matrix.row(i))
        denominator = 1
        for value in row:
            denominator = denominator * value.q // gcd(denominator, value.q)
        rows.append(([int(value * denominator) for value in row], denominator))
    return rows


def _minimum_shell(saturated):
    """Enumerate the norm-four shell using the existing 196560-vector owner."""
    left = (saturated.T * saturated).inv() * saturated.T
    rows = _integer_rows(left)
    vectors = []
    families = Counter()
    for family, point in minimum_vectors():
        coordinates = []
        integral = True
        for numerators, denominator in rows:
            numerator = sum(a * b for a, b in zip(numerators, point))
            if numerator % denominator:
                integral = False
                break
            coordinates.append(numerator // denominator)
        if not integral:
            continue
        coordinates = tuple(coordinates)
        if tuple(map(int, saturated * Matrix(coordinates))) != point:
            continue
        vectors.append(coordinates)
        families[family] += 1
    assert len(vectors) == 12
    assert dict(families) == {"two_four": 8, "octad": 4}
    return vectors, dict(families)


def _actor_coordinates(saturated, actor):
    left = (saturated.T * saturated).inv() * saturated.T
    action = left * actor * saturated
    assert all(value.q == 1 for value in action)
    return action


def certify():
    r, s = source_matrices()
    source, _, _ = source_sector_actions(r, s)
    del source  # The source-sector certification is performed by the parent.
    _, saturated, gram, _ = primitive_closure(4 * explicit_intertwiner())
    w, sl = target_actor()

    action_w = _actor_coordinates(saturated, w)
    action_s = _actor_coordinates(saturated, sl)
    assert action_w.T * gram * action_w == gram
    assert action_s.T * gram * action_s == gram
    assert action_w**3 == eye(6)
    assert action_s**2 == eye(6)
    assert action_s * action_w * action_s == action_w**2

    smith = smith_normal_form(gram, domain=ZZ)
    smith_invariants = [abs(int(smith[i, i])) for i in range(6)]
    assert smith_invariants == [2, 2, 6, 6, 6, 18]
    discriminant = int(gram.det())
    assert discriminant == 15552

    gram_inverse = gram.inv()
    minimum_vectors_in_basis, shell_families = _minimum_shell(saturated)
    shell_gram = Matrix(minimum_vectors_in_basis) * gram * Matrix(
        minimum_vectors_in_basis
    ).T
    pairwise_inner_products = Counter(
        shell_gram[i, j]
        for i, j in combinations(range(len(minimum_vectors_in_basis)), 2)
    )
    assert all(shell_gram[i, i] == 4 for i in range(12))
    assert pairwise_inner_products == Counter({0: 36, -2: 12, 2: 12, -4: 6})

    # The discriminant action is contragredient: a dual coordinate column x
    # transforms as A^{-T}x.  This is the action relevant to q on L*/L.
    discriminant_action_w = action_w.inv().T
    discriminant_action_s = action_s.inv().T
    assert discriminant_action_w**3 == eye(6)
    assert discriminant_action_s**2 == eye(6)
    assert discriminant_action_s * discriminant_action_w * discriminant_action_s == (
        discriminant_action_w**2
    )

    return {
        "status": "primitive_punctured_leech_discriminant_classified",
        "rank": 6,
        "primitive_gram": gram.tolist(),
        "discriminant": discriminant,
        "smith_invariants": smith_invariants,
        "discriminant_group": "Z/2 ⊕ Z/2 ⊕ (Z/6)^3 ⊕ Z/18",
        "discriminant_quadratic_form": "q([x]) = x^T G^{-1} x mod 2Z",
        "gram_inverse": gram_inverse.tolist(),
        "actor_action_on_primitive_basis": {
            "W_L": action_w.tolist(),
            "S_L": action_s.tolist(),
        },
        "actor_action_on_discriminant_coordinates": {
            "W_L": discriminant_action_w.tolist(),
            "S_L": discriminant_action_s.tolist(),
        },
        "actor_relations_verified": "W_L^3 = S_L^2 = 1; S_L W_L S_L = W_L^2",
        "minimum_physical_norm": 4,
        "kissing_number": len(minimum_vectors_in_basis),
        "minimum_shell_family_counts": shell_families,
        "minimum_shell_pairwise_inner_products": {
            str(key): value for key, value in sorted(pairwise_inner_products.items())
        },
        "named_isometry_class_identified": False,
        "qec_parameters_claimed": False,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(certify(), indent=2, default=str))
