"""Exact finite source-group and frame-shape audit for X369.

This derives the signed 9x9 real matrices from
X369OriginalSignedSourceGridAutomorphismExact.agda:

  sourceRotate   = diag(r, r, r)
  sourceMirror   = diag(s, -s, s)
  sourceNegative = -I

where r:(x,y,z)->(y,z,x) and s:(x,y,z)->(z,y,x).

It enumerates the generated group, computes exact characteristic
polynomials/fixed ranks, and records the obstruction to mapping the
full source group into the already-present abelian coordinate C6=<P,Q>.
It does not enumerate Co0 and does not claim that a 9D representation
is already a Leech subrepresentation.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from typing import Any

from sympy import Matrix, eye, factor


def perm3(target: tuple[int, int, int]) -> Matrix:
    return Matrix(3, 3, lambda i, j: int(i == target[j]))


def matrix_key(a: Matrix) -> tuple[Any, ...]:
    return tuple(a)


def order(a: Matrix, identity: Matrix) -> int:
    x = identity
    for n in range(1, 200):
        x = x * a
        if x == identity:
            return n
    raise AssertionError("finite order not found")


def fixed_rank(a: Matrix, identity: Matrix) -> int:
    return identity.rows - (a - identity).rank()


def signed_cycle_data(a: Matrix) -> tuple[tuple[int, int], ...] | None:
    n = a.rows
    permutation = []
    signs = []
    for j in range(n):
        support = [i for i in range(n) if a[i, j] != 0]
        if len(support) != 1 or abs(a[support[0], j]) != 1:
            return None
        permutation.append(support[0])
        signs.append(int(a[support[0], j]))
    result = []
    seen: set[int] = set()
    for start in range(n):
        if start in seen:
            continue
        current = start
        length = 0
        sign = 1
        while current not in seen:
            seen.add(current)
            length += 1
            sign *= signs[current]
            current = permutation[current]
        result.append((length, sign))
    return tuple(sorted(result))


def source_matrices() -> tuple[Matrix, Matrix, Matrix, Matrix]:
    identity = eye(9)
    rotation = perm3((1, 2, 0))
    mirror = perm3((2, 1, 0))
    source_rotate = Matrix.diag(rotation, rotation, rotation)
    source_mirror = Matrix.diag(mirror, -mirror, mirror)
    source_negative = -identity
    return identity, source_rotate, source_mirror, source_negative


def generated_group(generators: tuple[Matrix, ...], identity: Matrix) -> dict[tuple[Any, ...], Matrix]:
    group = {matrix_key(identity): identity}
    frontier = [identity]
    while frontier:
        current = frontier.pop()
        for generator in generators:
            candidate = current * generator
            key = matrix_key(candidate)
            if key not in group:
                group[key] = candidate
                frontier.append(candidate)
    return group


def actor_record(name: str, a: Matrix, identity: Matrix) -> dict[str, Any]:
    characteristic = factor(a.charpoly().as_expr())
    return {
        "name": name,
        "order": order(a, identity),
        "trace": int(a.trace()),
        "fixed_rank": fixed_rank(a, identity),
        "determinant": int(a.det()),
        "characteristic_polynomial": str(characteristic),
        "signed_cycles": signed_cycle_data(a),
    }


def certify() -> dict[str, Any]:
    identity, rotate, mirror, negative = source_matrices()
    group = generated_group((rotate, mirror, negative), identity)
    records = []
    for key, element in group.items():
        records.append(actor_record("element", element, identity))
    records.sort(key=lambda row: (row["order"], row["fixed_rank"], row["trace"], row["characteristic_polynomial"]))

    assert len(group) == 12
    assert mirror * rotate * mirror == rotate**-1
    assert negative * rotate == rotate * negative
    assert negative * mirror == mirror * negative

    # Character of the 9D source representation:
    # (identity, transposition, 3-cycle) = (9, 1, 0),
    # hence 2*trivial + sign + 3*standard for S3,
    # tensored with the nontrivial C2 character from sourceNegative.
    source_rotate = actor_record("sourceRotate", rotate, identity)
    source_mirror = actor_record("sourceMirror", mirror, identity)
    source_negative = actor_record("sourceNegative", negative, identity)

    # The selected P,Q actors generate an abelian C6. Any image of the
    # source mirror inside <P,Q> commutes with the image of sourceRotate,
    # contradicting s r s = r^-1 whenever the order-three image is nontrivial.
    pq_c6_failure = {
        "source_relation": "sourceMirror sourceRotate sourceMirror = sourceRotate^-1",
        "candidate_relation": "every element of <P,Q> commutes with P",
        "conclusion": "no nontrivial sourceRotate -> P or P^2 extension can map sourceMirror into <P,Q>",
    }

    # Order-three comparison against standard Co0 frame-shape data. The
    # source is only 9D; a 24D Co0 comparison requires a 15D complement.
    # For an order-three operator with fixed rank f, charpoly is
    # (x-1)^f (x^2+x+1)^((24-f)/2). The familiar 24D possibilities
    # include f=12 (trace 6), f=8 (trace 0), f=6 (trace -3), and
    # the fixed-point-free Eisenstein case f=0 (trace -12).
    co0_order3_comparison = {
        "source_fixed_rank": source_rotate["fixed_rank"],
        "source_trace": source_rotate["trace"],
        "source_characteristic_polynomial": source_rotate["characteristic_polynomial"],
        "required_24d_complement_dimension": 15,
        "reference_order3_fixed_ranks": [12, 8, 6, 0],
        "reference_order3_traces": [6, 0, -3, -12],
        "fixed_point_free_W_compatible_with_invariant_source_subspace": False,
        "reason": "W has 24D fixed rank 0, while sourceRotate has fixed rank 3; an invariant source subspace would force total fixed rank at least 3.",
        "scope": "necessary representation invariant only; not a full Co0 class enumeration",
    }

    return {
        "status": "source_group_and_frame_shape_audited",
        "source_dimension": 9,
        "generated_group_order": len(group),
        "generated_group_identification": "S3 x C2",
        "minimal_faithful_real_integral_dimension": 3,
        "source_representation_decomposition": "((2*trivial_S3) + sign_S3 + (3*standard_S3)) tensor sign_C2",
        "generators": [source_rotate, source_mirror, source_negative],
        "element_type_counts": dict(Counter((r["order"], r["fixed_rank"], r["trace"]) for r in records)),
        "element_records": records,
        "coordinate_C6_obstruction": pq_c6_failure,
        "co0_order3_comparison": co0_order3_comparison,
        "universal_co0_obstruction": False,
        "remaining_cut": "Search or classify a non-abelian Co0 actor triple satisfying the source S3 x C2 relations, glue preservation, and source-specific lattice intertwining.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    args = parser.parse_args()
    text = json.dumps(certify(), indent=2, sort_keys=True)
    if args.output:
        with open(args.output, "x", encoding="utf-8") as handle:
            handle.write(text)
            handle.write("\\n")
    print(text)
