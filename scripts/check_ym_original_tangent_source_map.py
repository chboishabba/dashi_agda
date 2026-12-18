#!/usr/bin/env python3
"""Exact finite SU(2) tangent -> original Wilson source map.

For a plaquette P = U0 U1 U2^-1 U3^-1 and left-trivialized tangent
δUi = Xi Ui, the source observable is the directional derivative

  d ReTr(P)[X] = ReTr(
    X0 U0 U1 U2^-1 U3^-1
  + U0 X1 U1 U2^-1 U3^-1
  - U0 U1 U2^-1 X2 U3^-1
  - U0 U1 U2^-1 U3^-1 X3 ).

The finite Q8 carrier makes every assertion exact over integers.  The test
also transports links and tangent insertions by a site gauge action and checks
that the resulting source observable is invariant.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445.  The quaternion finite
realization is a DASHI construction and is not a continuous-Haar theorem.
"""

from itertools import product


Q8 = ((1, 0, 0, 0), (-1, 0, 0, 0),
      (0, 1, 0, 0), (0, -1, 0, 0),
      (0, 0, 1, 0), (0, 0, -1, 0),
      (0, 0, 0, 1), (0, 0, 0, -1))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def mul(a, b):
    w, x, y, z = a
    v, p, q, r = b
    return (w*v-x*p-y*q-z*r,
            w*p+x*v+y*r-z*q,
            w*q-x*r+y*v+z*p,
            w*r+x*q-y*p+z*v)


def conj(a):
    return (a[0], -a[1], -a[2], -a[3])


def trace(a):
    return a[0]


def plaquette(links):
    return mul(mul(mul(links[0], links[1]), conj(links[2])), conj(links[3]))


def source_map(links, tangent):
    u0, u1, u2, u3 = links
    x0, x1, x2, x3 = tangent
    term0 = mul(mul(mul(mul(x0, u0), u1), conj(u2)), conj(u3))
    term1 = mul(mul(mul(mul(u0, x1), u1), conj(u2)), conj(u3))
    term2 = neg(mul(mul(mul(mul(u0, u1), conj(u2)), x2), conj(u3)))
    term3 = neg(mul(mul(mul(mul(u0, u1), conj(u2)), conj(u3)), x3))
    return trace(add(add(term0, term1), add(term2, term3)))


def jet_first(links, tangent):
    # Product-rule derivative, retained independently from source_map.
    factors = (links[0], links[1], conj(links[2]), conj(links[3]))
    deltas = (mul(tangent[0], links[0]),
              mul(tangent[1], links[1]),
              neg(mul(conj(links[2]), tangent[2])),
              neg(mul(conj(links[3]), tangent[3])))
    result = (0, 0, 0, 0)
    for slot in range(4):
        term = deltas[slot]
        for index, factor in enumerate(factors):
            if index != slot:
                term = mul(term, factor) if index > slot else term
        # Rebuild in order to avoid relying on the preceding accumulator.
        term = (1, 0, 0, 0)
        for index in range(4):
            term = mul(term, deltas[index] if index == slot else factors[index])
        result = add(result, term)
    return trace(result)


def gauge_transform(links, tangent, gamma):
    # Plaquette geometry has four corner sites: 0,1,2,3.  Links 2 and 3
    # appear inverted in P, but their underlying bond orientations are
    # 3->2 and 0->3 respectively.
    endpoints = ((0, 1), (1, 2), (3, 2), (0, 3))
    out_links = []
    out_tangent = []
    for index, (left_index, right_index) in enumerate(endpoints):
        left = gamma[left_index]
        right = conj(gamma[right_index])
        out_links.append(mul(mul(left, links[index]), right))
        adjoint = mul(mul(left, tangent[index]), conj(left))
        # `source_map` consumes the left-trivialized Lie insertion X, not the
        # full link variation δU = XU.  The transformed insertion is Ad_g X.
        out_tangent.append(adjoint)
    return tuple(out_links), tuple(out_tangent)


def main():
    checks = 0
    tangent = ((0, 1, 2, -1), (0, -2, 1, 1),
               (0, 1, -1, 2), (0, -1, -2, 1))
    for links in product(Q8, repeat=4):
        mapped = source_map(links, tangent)
        assert mapped == jet_first(links, tangent)
        checks += 1

        for gamma in (Q8[0], Q8[2], Q8[6]):
            transformed_links, transformed_tangent = gauge_transform(
                links, tangent, (gamma, Q8[0], Q8[4], Q8[7])
            )
            assert source_map(transformed_links, transformed_tangent) == mapped
            checks += 1

    assert source_map((Q8[0],) * 4, tangent) == 0
    checks += 1
    print(f"original SU(2) tangent-source map: {checks} exact checks PASS")
    print("verified: inverse-link signs and all four plaquette insertions")
    print("verified: source observable is gauge-invariant under transported tangent")
    print("OPEN: lift this finite map to the varying-cutoff SUN/Haar P.408 family")


if __name__ == "__main__":
    main()

