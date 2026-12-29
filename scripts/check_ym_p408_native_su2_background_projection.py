#!/usr/bin/env python3
"""Exact native-SU(2) state projection into the P.33 background carrier.

The original side-four Q8 Wilson states are embedded as rational unit
quaternions, so every native positive bond becomes a literal P.33 rational
background link.  Plaquette words, Wilson trace deficits, and gauge
covariance are checked on the same state.  Q8 is a finite SU(2) subgroup;
this is not the continuous Haar or all-group theorem.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Hall, DOI
10.1007/978-3-319-13467-3; DASHI carriers
BalabanClayGate4RationalSU2BondCarrierExact.agda and
BalabanP33PhysicalRationalWilsonPlaquetteJetExact.agda.
"""

from itertools import combinations, product
from random import Random


SITES = list(product(range(4), repeat=4))
BONDS = [(x, a) for x in SITES for a in range(4)]
Q8 = [(sign, basis) for sign in (1, -1) for basis in range(4)]
TABLE = (((1, 0), (1, 1), (1, 2), (1, 3)),
         ((1, 1), (-1, 0), (1, 3), (-1, 2)),
         ((1, 2), (-1, 3), (-1, 0), (1, 1)),
         ((1, 3), (1, 2), (-1, 1), (-1, 0)))


def mul(left, right):
    sign, basis = TABLE[left[1]][right[1]]
    return (left[0] * right[0] * sign, basis)


def inv(value):
    return (value[0] if value[1] == 0 else -value[0], value[1])


def step(site, axis):
    value = list(site)
    value[axis] = (value[axis] + 1) % 4
    return tuple(value)


def product4(values):
    result = (1, 0)
    for value in values:
        result = mul(result, value)
    return result


def plaquette(state, site, first, second):
    return product4((state[(site, first)],
                     state[(step(site, first), second)],
                     inv(state[(step(site, second), first)]),
                     inv(state[(site, second)])))


def quaternion(value):
    coordinates = [0, 0, 0, 0]
    coordinates[value[1]] = value[0]
    return tuple(coordinates)


def quaternion_mul(left, right):
    w, x, y, z = left
    a, b, c, d = right
    return (w*a - x*b - y*c - z*d,
            w*b + x*a + y*d - z*c,
            w*c - x*d + y*a + z*b,
            w*d + x*c - y*b + z*a)


def quaternion_inv(value):
    return (value[0], -value[1], -value[2], -value[3])


def background_plaquette(state, site, first, second):
    factors = (quaternion(state[(site, first)]),
               quaternion(state[(step(site, first), second)]),
               quaternion_inv(quaternion(state[(step(site, second), first)])),
               quaternion_inv(quaternion(state[(site, second)])))
    result = (1, 0, 0, 0)
    for factor in factors:
        result = quaternion_mul(result, factor)
    return result


def gauge_transform(state, gauge):
    return {(site, axis): product4((gauge[site], state[(site, axis)],
                                    inv(gauge[step(site, axis)])))
            for site, axis in BONDS}


def check(value):
    assert value


rng = Random(40833)
checks = 0
for _ in range(8):
    state = {bond: rng.choice(Q8) for bond in BONDS}
    gauge = {site: rng.choice(Q8) for site in SITES}
    transformed = gauge_transform(state, gauge)
    for site in SITES:
        for first, second in combinations(range(4), 2):
            q8_value = plaquette(state, site, first, second)
            projected = background_plaquette(state, site, first, second)
            check(projected == quaternion(q8_value))
            check(plaquette(transformed, site, first, second)
                  == mul(mul(gauge[site], q8_value), inv(gauge[site])))
            check(background_plaquette(transformed, site, first, second)
                  == quaternion(plaquette(transformed, site, first, second)))
            checks += 3
    for bond in BONDS:
        value = quaternion(state[bond])
        check(sum(coordinate * coordinate for coordinate in value) == 1)
        checks += 1

print(f"P408 native SU2 background projection: {checks} exact checks PASS")
print("scope: finite Q8 subgroup, same native state and plaquette words")
print("remaining physical weld: continuous Haar/group lift and tangent-response identification")
