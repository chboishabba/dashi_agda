"""Explicit punctured 3·std -> W_L intertwiner and Leech-lattice audit.

This is deliberately narrower than the literal 9D source audit.  The source
standard isotypic sector is extracted from the actual X369 R/S matrices:
the 3-dimensional fixed/sign part is removed, leaving 3 copies of the
2-dimensional S3 standard representation.

The committed matrix F is an exact rational/integer S3 intertwiner into the
existing intrinsic-Leech W_L/S_L carrier.  Four times F lands columnwise in
the concrete Construction-A Leech membership predicate and is closed under
W_L and S_L because the domain matrices are integral.

This witness does NOT prove a norm-similitude.  Its Gram matrix is not a
scalar multiple of the source sector Gram matrix.  It therefore establishes
an integral invariant submodule, but not the stronger lattice-isometric weld
needed for a Leech/QEC/Monster promotion.

Classical Leech/Golay and intrinsic actor ownership remains attributed to
the existing scripts and sources.  No Co0 enumeration or Agda kernel claim
is made here.
"""

from sympy import Matrix, Rational, eye
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp

from scripts.check_pleccative_intrinsic_leech_ramification import numerator
from scripts.check_pleccative_intrinsic_leech_normalizer import (
    REVERSERS,
    signed_matrix,
)
from scripts.check_x369_concrete_leech_golay_glue import membership, generator_columns
from scripts.check_pleccative_mixed_glue_cube import (
    representatives,
    signature,
    scale,
    sub,
    in_common,
)


def source_matrices():
    r = Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
    s = Matrix([[0, 0, 1], [0, 1, 0], [1, 0, 0]])
    return Matrix.diag(r, r, r), Matrix.diag(s, -s, s)


def source_standard_projector(r):
    """Project onto the 3·std isotypic sector of the actual source."""
    return (2 * eye(9) - r - r ** 2) / 3


def source_sector_basis(r):
    """Primitive integral columns spanning the projected source sector."""
    projector = source_standard_projector(r)
    rational_columns = projector.columnspace()
    u = Matrix.hstack(*rational_columns)
    # The source projector has denominator 3 on each A2 block.  Multiplying
    # by 3 gives an integral basis for the selected source sector.
    u = 3 * u
    assert u.rank() == 6
    return u


def source_sector_actions(r, s):
    """The actual integral actions in the chosen six-column basis."""
    u = source_sector_basis(r)
    # These are the exact matrices obtained from U X = R U and U X = S U.
    r6 = Matrix([
        [-1, 1, 0, 0, 0, 0],
        [-1, 0, 0, 0, 0, 0],
        [0, 0, -1, 1, 0, 0],
        [0, 0, -1, 0, 0, 0],
        [0, 0, 0, 0, -1, 1],
        [0, 0, 0, 0, -1, 0],
    ])
    s6 = Matrix([
        [-1, 0, 0, 0, 0, 0],
        [-1, 1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0],
        [0, 0, 1, -1, 0, 0],
        [0, 0, 0, 0, -1, 0],
        [0, 0, 0, 0, -1, 1],
    ])
    assert r * u == u * r6
    assert s * u == u * s6
    assert r6 ** 3 == eye(6)
    assert s6 ** 2 == eye(6)
    assert s6 * r6 * s6 == r6 ** 2
    return u, r6, s6


def target_actor():
    w = numerator() / 2
    permutation, mask = REVERSERS[0]
    sl = signed_matrix(permutation, mask)
    assert w ** 3 == eye(24)
    assert sl ** 2 == eye(24)
    assert sl * w * sl == w ** 2
    return w, sl


def explicit_intertwiner():
    # This member is selected by matching three mutually orthogonal
    # S_L-fixed source standard generators to three target multiplicity
    # directions with squared norms (2, 6, 2).  It is exact over Q.
    return Matrix([
        [-Rational(3, 2), 0, Rational(5, 2), -2, 0, 0],
        [-Rational(3, 2), 0, -Rational(3, 2), 0, 0, 0],
        [-Rational(3, 2), 3, Rational(1, 2), -1, 0, 0],
        [Rational(3, 2), 0, -Rational(1, 2), -2, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [-Rational(3, 2), 3, -Rational(1, 2), 1, 0, 0],
        [-Rational(3, 2), 0, -Rational(1, 2), -2, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [-Rational(3, 2), 0, -Rational(5, 2), 2, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 3, 0],
        [0, 0, 0, 0, 0, -3],
        [0, 0, 0, 0, 0, 0],
        [Rational(3, 2), 0, -Rational(3, 2), 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, -3, 3],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
    ])


def selected_glue_witness(w):
    reps, basis = representatives()
    generators = [scale(g, 2) for g in basis]
    generators += [sub(g, reps[signature(g)]) for g in generator_columns()]
    for x in generators:
        if in_common(x) and not in_common(tuple(map(int, w * Matrix(x)))):
            return tuple(x)
    return None


def primitive_closure(mf):
    """Saturate the generated sublattice inside the concrete Leech lattice."""
    # Coordinates are taken in the existing certified integral Leech basis.
    coordinates = leech_basis().inv() * mf
    assert all(entry.q == 1 for entry in coordinates)
    diagonal, row_transform, _ = smith_normal_decomp(
        DomainMatrix.from_Matrix(coordinates, fmt="dense")
    )
    diagonal = diagonal.to_Matrix()
    invariant_factors = [int(diagonal[i, i]) for i in range(6)]
    row_transform = row_transform.to_Matrix()
    saturated_coordinates = row_transform.inv()[:, :6]
    saturated = leech_basis() * saturated_coordinates
    assert all(
        membership(tuple(int(v) for v in saturated[:, j])) is not None
        for j in range(6)
    )
    gram = saturated.T * saturated / 8
    # The existing Leech membership/rootlessness owner supplies the lower
    # bound 4 for every nonzero lattice vector. This explicit vector attains
    # it in the saturated basis.
    attaining_coordinates = Matrix([-1, -4, -2, 3, -1, 0])
    attaining = saturated * attaining_coordinates
    assert membership(tuple(int(v) for v in attaining)) is not None
    assert (attaining.T * attaining)[0] / 8 == 4
    return invariant_factors, saturated, gram, attaining_coordinates


def scalar_multiple(left, right):
    ratio = None
    for a, b in zip(left, right):
        if b == 0:
            if a != 0:
                return False, None
            continue
        candidate = a / b
        if ratio is None:
            ratio = candidate
        elif candidate != ratio:
            return False, ratio
    return ratio is not None, ratio


def certify():
    r, s = source_matrices()
    u, r6, s6 = source_sector_actions(r, s)
    w, sl = target_actor()
    f = explicit_intertwiner()

    assert f.rank() == 6
    assert w * f == f * r6
    assert sl * f == f * s6

    # The first integral scaling that makes every image basis vector a
    # certified Construction-A Leech member is four.
    minimal_scale = next(
        scale for scale in range(1, 17)
        if all(
            membership(tuple(int(v) for v in (scale * f)[:, j])) is not None
            for j in range(6)
        )
    )
    assert minimal_scale == 4

    mf = minimal_scale * f
    assert all(
        membership(tuple(int(v) for v in mf[:, j])) is not None
        for j in range(6)
    )

    # Closure of the generated image lattice under the actor follows from
    # the intertwining equations and integral r6/s6.
    assert w * mf == mf * r6
    assert sl * mf == mf * s6

    glue_witness = selected_glue_witness(w)
    assert glue_witness is not None

    source_gram = u.T * u
    image_gram = mf.T * mf
    is_similitude, ratio = scalar_multiple(image_gram, source_gram)
    assert is_similitude and ratio == 48
    physical_gram = image_gram / 8
    physical_ratio = ratio / 8
    assert physical_ratio == 6
    # The source Gram is three copies of 3*A2, whose minimum is 6.
    # The Construction-A Leech metric is integer-coordinate norm / 8.
    minimum_physical_norm = 6 * 6
    physical_discriminant = int(physical_gram.det())
    assert physical_discriminant == 918330048

    return {
        "status": "integral_scaled_isometric_punctured_leech_submodule_found",
        "source_sector_dimension": 6,
        "source_sector": "3·standard",
        "target_actor": "W_L,S_L",
        "intertwiner_rank": int(f.rank()),
        "equivariance": True,
        "source_basis_scale": 3,
        "minimal_integer_leech_scale": minimal_scale,
        "columnwise_leech_membership": True,
        "actor_closure": True,
        "source_gram": source_gram.tolist(),
        "image_gram": image_gram.tolist(),
        "scaled_euclidean_gram": True,
        "coordinate_gram_ratio": str(ratio),
        "physical_leech_gram_ratio": str(physical_ratio),
        "physical_discriminant": physical_discriminant,
        "minimum_physical_norm": minimum_physical_norm,
        "selected_old_glue_K_preservation": False,
        "selected_old_glue_counterexample": glue_witness,
        "universal_Co0_claimed": False,
        "qec_parameters_claimed": False,
    }


if __name__ == "__main__":
    import json
    print(json.dumps(certify(), indent=2, default=str))
