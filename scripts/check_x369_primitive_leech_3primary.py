"""Extract the 3-primary discriminant form and its isotropic subgroups.

The parent checker certifies the primitive rank-six Leech sector.  This file
works directly with its integral Gram matrix ``G`` and the presentation

    L*/L = Z^6 / G Z^6,
    q([y]) = y^T G^{-1} y (mod 2 Z).

It enumerates the 3-primary subgroup, the 3-torsion layer, every q-isotropic
subgroup, and the subgroups invariant under both descended W_L and S_L
actions.  It does not turn an isotropic subgroup into a QEC code: that needs a
separate physical noise/decoder contract.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from scripts.check_x369_punctured_standard_wl_intertwiner import (
    explicit_intertwiner,
    primitive_closure,
    target_actor,
)
from scripts.check_x369_primitive_leech_discriminant import _actor_coordinates


ZERO = None


def _fraction_key(matrix, vector):
    return tuple(Fraction(int(value.p), int(value.q)) % 1 for value in matrix * Matrix(vector))


def _add(left, right):
    return tuple((a + b) % 1 for a, b in zip(left, right))


def _order(element, zero):
    current = zero
    for order in range(1, 19):
        current = _add(current, element)
        if current == zero:
            return order
    raise AssertionError("discriminant element order exceeded exponent 18")


def _is_zero_mod_two(value):
    return value.q == 1 and value.p % 2 == 0


def _enumerate_discriminant(gram):
    integer_gram = Matrix([[int(value) for value in row] for row in gram.tolist()])
    hnf = hermite_normal_form(integer_gram)
    hnf_inverse = hnf.inv()
    dimensions = [int(hnf[i, i]) for i in range(6)]
    representatives = {}
    for vector in product(*[range(dimension) for dimension in dimensions]):
        representatives[_fraction_key(hnf_inverse, vector)] = vector
    assert len(representatives) == abs(int(integer_gram.det()))
    zero = (Fraction(0),) * 6
    inverse = integer_gram.inv()
    quadratic = {
        element: (Matrix(representatives[element]).T * inverse * Matrix(
            representatives[element]
        ))[0]
        for element in representatives
    }
    return hnf, representatives, zero, quadratic


def _subgroup_closure(generator, subgroup, zero):
    result = set(subgroup)
    current = zero
    for _ in range(_order(generator, zero)):
        result.update(_add(current, element) for element in subgroup)
        current = _add(current, generator)
    return frozenset(result)


def _isotropic_subgroups(elements, quadratic, zero):
    subgroups = {frozenset((zero,))}
    changed = True
    while changed:
        changed = False
        for subgroup in list(subgroups):
            for generator in elements:
                candidate = _subgroup_closure(generator, subgroup, zero)
                if all(_is_zero_mod_two(quadratic[element]) for element in candidate):
                    if candidate not in subgroups:
                        subgroups.add(candidate)
                        changed = True
    return subgroups


def certify():
    _, saturated, gram, _ = primitive_closure(4 * explicit_intertwiner())
    action_w = _actor_coordinates(saturated, target_actor()[0])
    action_s = _actor_coordinates(saturated, target_actor()[1])
    action_w_dual = action_w.inv().T
    action_s_dual = action_s.inv().T

    hnf, representatives, zero, quadratic = _enumerate_discriminant(gram)
    hnf_inverse = hnf.inv()

    def act(action, element):
        return _fraction_key(
            hnf_inverse,
            tuple(int(value) for value in action * Matrix(representatives[element])),
        )

    d3 = [
        element
        for element in representatives
        if _order(element, zero) in (1, 3, 9)
    ]
    d3_torsion = [element for element in d3 if _order(element, zero) <= 3]
    assert len(d3) == 243
    assert len(d3_torsion) == 81
    assert Counter(_order(element, zero) for element in d3) == Counter(
        {1: 1, 3: 80, 9: 162}
    )

    q_zero = [element for element in d3 if _is_zero_mod_two(quadratic[element])]
    q_zero_torsion = [
        element for element in d3_torsion if _is_zero_mod_two(quadratic[element])
    ]
    assert len(q_zero) == 27
    assert len(q_zero_torsion) == 27
    assert Counter(str(quadratic[element] % 2) for element in d3_torsion) == Counter(
        {"0": 27, "2/3": 36, "4/3": 18}
    )

    subgroups = _isotropic_subgroups(q_zero, quadratic, zero)
    maximal = [
        subgroup
        for subgroup in subgroups
        if not any(subgroup < larger for larger in subgroups)
    ]
    invariant = [
        subgroup
        for subgroup in subgroups
        if all(
            act(action, element) in subgroup
            for action in (action_w_dual, action_s_dual)
            for element in subgroup
        )
    ]
    invariant_maximal = [subgroup for subgroup in maximal if subgroup in invariant]
    assert Counter(len(subgroup) for subgroup in subgroups) == Counter({1: 1, 3: 13, 9: 4})
    assert Counter(len(subgroup) for subgroup in maximal) == Counter({9: 4})
    assert Counter(len(subgroup) for subgroup in invariant) == Counter({1: 1, 3: 1})
    assert not invariant_maximal

    nontrivial_invariant = next(subgroup for subgroup in invariant if len(subgroup) == 3)
    generators = [element for element in nontrivial_invariant if element != zero]
    assert len(generators) == 2
    assert all(act(action_w_dual, element) == element for element in generators)
    assert {act(action_s_dual, element) for element in generators} == set(generators)

    return {
        "status": "primitive_leech_3primary_form_enumerated",
        "d3_group": "(Z/3)^3 ⊕ Z/9",
        "d3_order": len(d3),
        "d3_exponent": 9,
        "d3_torsion_group": "(Z/3)^4",
        "d3_torsion_order": len(d3_torsion),
        "d3_element_orders": {str(k): v for k, v in sorted(Counter(_order(e, zero) for e in d3).items())},
        "q_zero_elements": len(q_zero),
        "q_zero_torsion_elements": len(q_zero_torsion),
        "q_values_on_d3_torsion": {str(k): v for k, v in sorted(Counter(str(quadratic[e] % 2) for e in d3_torsion).items())},
        "isotropic_subgroup_count": len(subgroups),
        "isotropic_subgroup_sizes": {str(k): v for k, v in sorted(Counter(len(s) for s in subgroups).items())},
        "maximal_isotropic_count": len(maximal),
        "maximal_isotropic_sizes": {str(k): v for k, v in sorted(Counter(len(s) for s in maximal).items())},
        "invariant_isotropic_count": len(invariant),
        "invariant_isotropic_sizes": {str(k): v for k, v in sorted(Counter(len(s) for s in invariant).items())},
        "invariant_maximal_isotropic_count": len(invariant_maximal),
        "nontrivial_invariant_subgroup_order": len(nontrivial_invariant),
        "nontrivial_invariant_subgroup_representatives": [
            list(representatives[element]) for element in generators
        ],
        "nontrivial_invariant_overlattice_discriminant": 15552 // 3**2,
        "maximal_isotropic_overlattice_discriminant": 15552 // 9**2,
        "qec_parameters_claimed": False,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(certify(), indent=2, default=str))
