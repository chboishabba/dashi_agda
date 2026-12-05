"""Finite public arithmetic controls; not Lean execution or analytic GRH."""
from math import gcd, prod
from sympy import factorint, isprime, primitive_root, totient


def dual(q):
    units = [a for a in range(q) if gcd(a, q) == 1]
    order = len(units)
    ell = order + 1
    while not isprime(ell):
        ell += order
    root = pow(int(primitive_root(ell) or 1), (ell - 1) // order, ell)
    roots = [pow(root, i, ell) for i in range(order)]
    one = 1 % q
    subgroup = {one}
    chars = [{one: 1}]
    for b in units:
        if b in subgroup:
            continue
        powers = [one]
        z = b
        while z not in subgroup:
            powers.append(z)
            z = z * b % q
        new_chars = []
        for chi in chars:
            for r in roots:
                if pow(r, len(powers), ell) == chi[z]:
                    new_chars.append({h * u % q: v * pow(r, i, ell) % ell
                                      for h, v in chi.items()
                                      for i, u in enumerate(powers)})
        subgroup = {h * u % q for h in subgroup for u in powers}
        chars = new_chars
    assert len(chars) == order == int(totient(q))
    assert len({tuple(sorted(c.items())) for c in chars}) == order
    for chi in chars:
        assert all(chi[a * b % q] == chi[a] * chi[b] % ell
                   for a in units for b in units)
    return units, chars, ell


def main():
    factors = [factorint(n) if n >= 2 else {} for n in range(129)]
    base = [next(iter(f)) if len(f) == 1 else 1 for f in factors]
    prime = [bool(n >= 2 and isprime(n)) for n in range(129)]
    orthogonal = weighted = splits = 0
    for q in range(1, 25):
        units, chars, ell = dual(q)
        for a in units:
            for b in range(q):
                assert sum(pow(c[a], -1, ell) * c.get(b, 0) for c in chars) % ell == (
                    len(units) if a == b else 0)
                orthogonal += 1
            twists = [0] * len(chars)
            selected = 0
            for x in range(129):
                w = x*x + 1  # arbitrary exact integer weights, not logarithms
                selected += w if x % q == a else 0
                for i, c in enumerate(chars):
                    twists[i] = (twists[i] + w*c.get(x % q, 0)) % ell
                assert sum(pow(c[a], -1, ell)*t for c, t in zip(chars, twists)) % ell == (
                    len(units)*selected % ell)
                weighted += 1
        for a in range(q):
            psi_product = theta_product = residual_product = 1
            support = 0
            for x in range(129):
                if x % q == a and base[x] != 1:
                    psi_product *= base[x]
                    if prime[x]:
                        theta_product *= x
                    else:
                        residual_product *= base[x]
                        support += 1
                # Log sums are represented exactly by products of their bases.
                assert psi_product == theta_product * residual_product
                assert residual_product <= max(1, x)**support
                assert (theta_product > 1) == any(prime[n] and n % q == a
                                                  for n in range(x+1))
                splits += 1
    assert prod(base[n] for n in range(10) if n % 8 == 1) == 3
    assert not any(prime[n] for n in range(10) if n % 8 == 1)
    print(f'PASS orthogonality={orthogonal} weighted={weighted} split_bound_witness={splits}')


if __name__ == '__main__':
    main()
