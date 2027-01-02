"""Finite candidate-family audit for the X369 pleccative bridge.

This checks the actor families already present in the repository.  It does
not enumerate Co_0 and does not invent an X369-to-Leech coordinate map.

The selected P/Q C6 actors preserve the selected common sublattice and
commute with one another, but their order-three member has a nonzero fixed
space.  The intrinsic W actor is fixed-point-free and integral on the
concrete Leech presentation, but fails the selected common-glue and C6
commutation tests.

The result therefore distinguishes:
  compatible coordinate C6 action
from
  compatible fixed-point-free Eisenstein complex structure.
"""

from __future__ import annotations

import argparse
import json
from typing import Any

from sympy import Matrix, eye

from scripts.check_pleccative_intrinsic_leech_ramification import numerator
from scripts.check_pleccative_mixed_glue_cube import P, Q
from scripts.check_x369_three_e8_leech_common_glue import geometry, integer


def permutation_matrix(p: tuple[int, ...]) -> Matrix:
    return Matrix(24, 24, lambda i, j: int(i == p[j]))


def integral_matrix(a: Matrix) -> bool:
    return all(x.q == 1 for x in a)


def fixed_rank(a: Matrix) -> int:
    return 24 - (a - eye(24)).rank()


def preserves_common_glue(a: Matrix, common: Matrix, common_inverse: Matrix) -> bool:
    return integral_matrix(common_inverse * a * common)


def actor_row(
    name: str,
    actor: Matrix,
    common: Matrix,
    common_inverse: Matrix,
    p: Matrix,
    q: Matrix,
) -> dict[str, Any]:
    return {
        "name": name,
        "order_three": actor**3 == eye(24),
        "real_isometry": actor.T * actor == eye(24),
        "fixed_rank": fixed_rank(actor),
        "fixed_point_free": fixed_rank(actor) == 0,
        "common_glue_preserved": preserves_common_glue(actor, common, common_inverse),
        "commutes_with_P": actor * p == p * actor,
        "commutes_with_Q": actor * q == q * actor,
        "candidate_for_fixed_point_free_eisenstein_actor": (
            actor**3 == eye(24)
            and actor.T * actor == eye(24)
            and fixed_rank(actor) == 0
        ),
    }


def certify() -> dict[str, Any]:
    p = permutation_matrix(tuple(P))
    q = permutation_matrix(tuple(Q))
    w = numerator() / 2
    _, common, common_inverse, _ = geometry()

    rows = []
    for i in range(3):
        for j in range(2):
            rows.append(
                actor_row(
                    f"P^{i}Q^{j}",
                    p**i * q**j,
                    common,
                    common_inverse,
                    p,
                    q,
                )
            )
    rows.extend(
        [
            actor_row("W", w, common, common_inverse, p, q),
            actor_row("W^2", w**2, common, common_inverse, p, q),
        ]
    )

    # The C6 family has a compatible coordinate action, but no
    # fixed-point-free order-three Eisenstein actor.
    c6_rows = rows[:6]
    assert all(row["common_glue_preserved"] for row in c6_rows)
    assert all(row["commutes_with_P"] and row["commutes_with_Q"] for row in c6_rows)
    assert not any(
        row["candidate_for_fixed_point_free_eisenstein_actor"] for row in c6_rows
    )

    # The intrinsic actor has the desired order/isometry/fixed-space
    # properties, but fails exactly the selected glue/commutation boundary.
    for row in rows[6:]:
        assert row["order_three"]
        assert row["real_isometry"]
        assert row["fixed_point_free"]
        assert not row["common_glue_preserved"]
        assert not row["commutes_with_P"]
        assert not row["commutes_with_Q"]

    return {
        "status": "existing_candidate_family_separated",
        "scope": (
            "six explicit P^i Q^j actors plus W and W^2; not a "
            "universal Co0 enumeration"
        ),
        "rows": rows,
        "conclusion": {
            "compatible_coordinate_C6_exists": True,
            "compatible_fixed_point_free_eisenstein_actor_in_checked_family": False,
            "x369_source_action_aligned": False,
            "universal_obstruction": False,
        },
        "remaining_cut": (
            "Supply or reuse a source-owned map from the X369 signed "
            "generators into a wider certified Co0 actor family, or prove "
            "the class-level obstruction over that family."
        ),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    args = parser.parse_args()
    receipt = json.dumps(certify(), indent=2, sort_keys=True)
    if args.output:
        with open(args.output, "x", encoding="utf-8") as handle:
            handle.write(receipt)
            handle.write("\n")
    print(receipt)
