"""Audit the existing non-abelian intrinsic-Leech S3 x C2 candidate.

This reuses the committed W_L and signed normalizer involution S from the
pleccative intrinsic-Leech owners, and the literal 9D X369 source matrices.
It deliberately distinguishes:
  * a genuine Co0/Leech triple,
  * preservation of the selected E8^3 common glue K, and
  * an injective linear intertwiner for the literal X369 representation.

The result is a selected-candidate audit, not a universal Co0 enumeration.
"""
from sympy import Matrix, eye

from scripts.check_pleccative_intrinsic_leech_ramification import (
    BLOCKS,
    numerator,
    rotate,
)
from scripts.check_pleccative_intrinsic_leech_normalizer import (
    REVERSERS,
    signed_matrix,
)
from scripts.check_x369_concrete_leech_golay_glue import (
    generator_columns,
    membership,
)
from scripts.check_pleccative_mixed_glue_cube import (
    representatives,
    signature,
    scale,
    sub,
    in_common,
)


def block3():
    r = Matrix(3, 3, lambda i, j: int((i, j) in ((0, 1), (1, 2), (2, 0))))
    s = Matrix(3, 3, lambda i, j: int((i, j) in ((0, 2), (1, 1), (2, 0))))
    return r, s


def source_matrices():
    r, s = block3()
    return Matrix.diag(r, r, r), Matrix.diag(s, -s, s), -eye(9)


def fixed_rank(m):
    return 24 - (m - eye(m.rows)).rank()


def source_fixed_rank(m):
    return 9 - (m - eye(9)).rank()


def selected_common_glue_generators():
    # This is the same explicit K-generator construction used by the
    # existing mixed-glue checker; no new glue presentation is introduced.
    reps, basis = representatives()
    kernel = [scale(g, 2) for g in basis]
    kernel += [sub(g, reps[signature(g)]) for g in generator_columns()]
    return kernel


def preserves_selected_glue(m):
    return all(
        in_common(tuple(map(int, m * Matrix(x))))
        for x in selected_common_glue_generators()
    )


def source_s3_multiplicities():
    # Characters on (identity, 3-cycle, transposition).
    # The literal source has [9, 0, 1] and decomposes as
    # 2 trivial + 1 sign + 3 standard.
    return dict(trivial=2, sign=1, standard=3)


def s3_multiplicities(identity_trace, cycle_trace, transposition_trace):
    return dict(
        trivial=(identity_trace + 2 * cycle_trace + 3 * transposition_trace) // 6,
        sign=(identity_trace + 2 * cycle_trace - 3 * transposition_trace) // 6,
        standard=(2 * identity_trace - 2 * cycle_trace) // 6,
    )


def certify():
    w = numerator() / 2
    # The first committed adjacent-block reverser is the selected S.
    p, mask = REVERSERS[0]
    s = signed_matrix(p, mask)
    n = -eye(24)

    # Genuine concrete-Leech group relations.
    assert w ** 3 == eye(24)
    assert s ** 2 == eye(24)
    assert s * w * s == w * w
    assert n * w == w * n and n * s == s * n
    assert all(
        membership(tuple(map(int, m * Matrix(x)))) is not None
        for m in (w, s, n)
        for x in generator_columns()
    )

    # Explicit selected-glue failure: the existing W witness is enough to
    # reject the whole triple as a K-preserving triple.
    k_generators = selected_common_glue_generators()
    w_bad = next(
        x for x in k_generators
        if in_common(x) and not in_common(tuple(map(int, w * Matrix(x))))
    )

    r9, s9, n9 = source_matrices()
    assert r9 ** 3 == eye(9)
    assert s9 ** 2 == eye(9)
    assert s9 * r9 * s9 == r9 ** 2
    assert n9 ** 2 == eye(9)
    assert n9 * r9 == r9 * n9 and n9 * s9 == s9 * n9

    # Necessary invariant-subspace obstruction for any injective linear
    # intertwiner sending sourceRotate to W_L: sourceRotate has 3 fixed
    # directions, W_L has none.
    source_r_fixed = source_fixed_rank(r9)
    target_w_fixed = fixed_rank(w)
    assert source_r_fixed == 3
    assert target_w_fixed == 0

    source_chars = dict(identity_trace=9,
                        cycle_trace=int(r9.trace()),
                        transposition_trace=int(s9.trace()))
    target_chars = dict(identity_trace=int(eye(24).trace()),
                        cycle_trace=int(w.trace()),
                        transposition_trace=int(s.trace()))
    source_mult = s3_multiplicities(**source_chars)
    target_mult = s3_multiplicities(**target_chars)
    assert source_mult == source_s3_multiplicities()
    assert target_mult["trivial"] == 0 and target_mult["sign"] == 0

    return dict(
        status="known_nonabelian_triple_found_but_requested_weld_excluded",
        target_triple=dict(
            rotate="W_L",
            mirror="S_L",
            negative="-I_24",
            group="S3 x C2",
            order=12,
            relations=["W_L^3=1", "S_L^2=1",
                       "S_L W_L S_L=W_L^2", "-I_24 central"],
            concrete_leech_preserved=True,
        ),
        selected_glue=dict(
            name="selected E8^3 common glue K",
            W_L_preserved=False,
            counterexample=list(w_bad),
            triple_preserved=False,
        ),
        literal_x369_source=dict(
            group="S3 x C2",
            dimension=9,
            source_fixed_rank_R=source_r_fixed,
            target_fixed_rank_W=target_w_fixed,
            fixed_rank_obstruction=True,
            source_S3_character=source_chars,
            target_S3_character=target_chars,
            source_S3_multiplicity=source_mult,
            target_S3_multiplicity=target_mult,
            injective_linear_intertwiner=False,
        ),
        known_glue_preserving_family=dict(
            family="P^i Q^j",
            preserves_selected_glue=True,
            group="C6",
            nonabelian_source_realization=False,
        ),
        scope=(
            "Excludes the committed W_L/S_L/-I24 candidate and the "
            "commuting P,Q family. Does not quantify over every Co0 "
            "conjugacy class or every possible glue chart."
        ),
    )


if __name__ == "__main__":
    import json
    print(json.dumps(certify(), indent=2, default=str))
