"""Max-cut certificate for the selected X369 -> Eisenstein -> Leech route.

This composes the repository's existing exact finite checkers.  It does not
invent a source-to-lattice map and it does not turn the result into a
universal no-go theorem.

The selected intrinsic order-three actor is an integral automorphism of the
concrete Construction-A Leech presentation, but it is not compatible with the
selected common E8^3 glue/chamber or the selected coordinate C6 actors.  The
3-adic E8^3 transport remains phase-equivariant at every checked modulus, but
does not promote to an integral real isometry.

Classical Leech, Golay, Eisenstein, and Monster facts remain attributed to
their existing source owners.  This file only composes their X369-specific
boundary checks.
"""

from __future__ import annotations

import argparse
import json
from typing import Any

from scripts.check_pleccative_intrinsic_leech_ramification import (
    certify as certify_intrinsic,
)
from scripts.check_pleccative_e8_leech_phase_3adic_isometry import (
    certify as certify_phase,
)


def certify(depth: int = 8, shell: bool = False) -> dict[str, Any]:
    """Return the selected-path result or fail closed on a changed witness."""

    intrinsic = certify_intrinsic(shell=shell)
    phase = certify_phase(depth=depth)

    # These are the exact finite boundary facts required for the selected
    # candidate route.  If a future source change alters one, this certificate
    # must stop rather than silently changing the theorem.
    assert intrinsic["intrinsic_order"] == 3
    assert intrinsic["real_fixed_rank"] == 0
    assert intrinsic["ramified_index"] == 3**12
    assert intrinsic["alternating_rank"] == 12
    assert intrinsic["common_glue_preserved"] is False
    assert intrinsic["coordinate_C6_commutes"] is False
    assert intrinsic["common_glue_counterexample"] is not None

    assert phase["status"] == "selected_phase_equivariant_3adic_isometry"
    assert phase["all_depths_by_newton"] is True
    assert phase["integral_real_isometry"] is False
    assert phase["common_ambient_chart_identity"] is False
    assert phase["monster_intertwiner"] is False

    return {
        "status": "selected_first_arrow_obstructed",
        "theorem_scope": (
            "The selected intrinsic Eisenstein actor cannot be the "
            "common-glue-preserving lift of the selected X369/E8^3 route."
        ),
        "not_claimed": [
            "no X369-to-Leech map exists for every possible actor or glue",
            "the selected intrinsic actor is not an automorphism of the "
            "concrete Leech lattice",
            "an X369 action has already been transported into the Griess "
            "representation",
        ],
        "source_action": {
            "owner": (
                "DASHI/Cognition/PNF/"
                "X369OriginalSignedSourceGridAutomorphismExact.agda"
            ),
            "proved_scope": (
                "signed coordinate S3 generators preserve the finite "
                "nonwrapping 369 hyperfabric adjacency and marked-source "
                "closure"
            ),
            "transport_to_selected_actor": "not inhabited",
        },
        "intrinsic_leech_actor": intrinsic,
        "e8_to_leech_phase_transport": phase,
        "boundary_verdict": {
            "finite_leech_isometry": True,
            "common_e8_c3_glue_preservation": False,
            "coordinate_c6_commutation": False,
            "integral_real_e8c3_to_leech_isometry": False,
            "full_monster_intertwiner": False,
            "griess_product_weld": "downstream and uninhabited",
        },
        "next_positive_cut": (
            "Choose an alternative integral Leech actor/glue chart whose "
            "action is explicitly intertwined with the X369 generators, or "
            "prove that the X369 source action itself cannot preserve the "
            "selected glue."
        ),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", type=int, default=8)
    parser.add_argument("--shell", action="store_true")
    parser.add_argument("--output", type=str)
    args = parser.parse_args()

    receipt = certify(depth=args.depth, shell=args.shell)
    rendered = json.dumps(receipt, indent=2, sort_keys=True, default=str)
    if args.output:
        with open(args.output, "x", encoding="utf-8") as handle:
            handle.write(rendered)
            handle.write("\n")
    print(rendered)
