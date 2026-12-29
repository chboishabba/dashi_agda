"""Exact finite controls for the TG159 two-ended phase and crossing bounds.

DASHI extension of Johl Brown / DASHI TG156 PO1–2 and TG158 JP1–3,
chboishabba/dashi_agda @ 7a902b23b4359b92c60578c86aaf26c7bfa9664d.
Physical conventions follow Wilson (1974), doi:10.1103/PhysRevD.10.2445,
and Lüscher (1977), doi:10.1007/BF01614090. Models below are finite
spectral tests only. Project the two products AFTER restricting endpoints.
"""
from collections import defaultdict
from itertools import product

from sympy import I, Matrix, Rational as Q, Symbol, cancel, diag, eye, zeros

checks = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError("failed exact phase control")
    checks += 1


def sq(x):
    return (x * x.conjugate()).expand()


def hs(x):
    return sum(map(sq, x))


def directed(x, y, charge):
    # Single basis vector per joint phase. The inner product may have
    # negative real part on individual blocks when V does not commute.
    cells = defaultdict(lambda: [0, 0, 0])
    for i, j in product(range(9), repeat=2):
        a, b = x[i, j], y[i, j]
        if (i // 3 - j // 3) % 3 != charge:
            check(a == b == 0)
            continue
        r, d = sq(a), sq(b)
        dot = (a.conjugate() * b).as_real_imag()[0]
        check(dot**2 <= r * d)
        check(4 * r * d <= (r + d)**2)  # block affinity ≤ arithmetic mean
        block = cells[i // 3]
        block[0] += r
        block[1] += d
        block[2] += dot
    for r, d, dot in cells.values():
        check(dot**2 <= r * d)
    return tuple(map(sum, zip(*cells.values())))


def rectangles(energies, width, offsets):
    """Ordered equal or doubly adjacent cells at the original hard cut."""
    groups = defaultdict(list)
    for i, e in enumerate(energies):
        if e >= 1:
            groups[tuple((e - s) // width for s in offsets)].append(i)
    for key, left in groups.items():
        for other, right in groups.items():
            if key == other or all(abs(a - b) == 1 for a, b in zip(key, other)):
                yield tuple(left), tuple(right)


def trim(energies, width, left, right):
    """Disjoint first dyadic split of E_high and E_low + width.

    The lattice in these tests is integral. Unit leaves are boundary
    eigenspaces. At real energies keep descending for unequal arguments
    and add equality separately by spectral level.
    """
    flip = energies[left[0]] < energies[right[0]]
    high, low = (right, left) if flip else (left, right)
    check(min(energies[i] for i in high) > max(energies[j] for j in low))

    def visit(hi, lo, base, length):
        if not hi or not lo:
            return
        if length == 1:
            yield hi, lo
            return
        half = length // 2
        mid = base + half
        h0 = tuple(i for i in hi if energies[i] < mid)
        h1 = tuple(i for i in hi if energies[i] >= mid)
        l0 = tuple(j for j in lo if energies[j] + width < mid)
        l1 = tuple(j for j in lo if energies[j] + width >= mid)
        if h0 and l1:
            yield h0, l1
        yield from visit(h0, l0, base, half)
        yield from visit(h1, l1, mid, half)

    size = 1 << (max(energies) + width).bit_length()
    for hi, lo in visit(high, low, 0, size):
        yield (lo, hi) if flip else (hi, lo)


def noncommuting():
    # V labels the three coordinates within q. O rotates the transfer
    # eigenvectors within q. H is a charged normal complex mark.
    basis = Matrix([[3, -4, 0], [4, 3, 0], [0, 0, 5]]) / 5
    o = diag(basis, basis.T, basis)
    block = Matrix([[1, I, 2], [-I, 0, 1], [2, 1, 1]])
    energies = [0, 2, 4, 1, 3, 4, 1, 2, 5]
    lambdas = [Q(1, 2)**e for e in energies]
    # N=8, b=2, u=v=0, a=log 2. Work throughout before dividing by Z.
    t = diag(*[z**4 for z in lambdas])
    v = diag(*([0, 1, 2] * 3))  # distinct labels, same commutant as V
    for c in (1, 2):
        h = Matrix(9, 9, lambda i, j: block[i % 3, j % 3]
                   if (i // 3 - j // 3) % 3 == c else 0)
        check(h * h.H == h.H * h)
        check(h * v != v * h)
        h0 = o.T * h * o
        for width in (2, 3):
            pieces = {}
            total = [0, 0, 0]
            trimmed = [0, 0, 0]

            def measure(left, right):
                pair = left, right
                if pair not in pieces:
                    p, r = (diag(*[int(i in group) for i in range(9)])
                            for group in pair)
                    s = o * t * p * o.T
                    x = o * p * t * h0 * r * o.T
                    y = o * p * h0 * t * r * o.T
                    out, inc, dot = directed(x, y, c)
                    g = sum(t[i, i] * t[j, j] * sq(h0[i, j])
                            for i, j in product(left, right))
                    check(dot == g)
                    check(out == hs(x) and inc == hs(y))
                    if left == right:
                        rm = o * r * o.T
                        check(out + hs(s * h * (eye(9) - rm)) == hs(s * h))
                        check(inc + hs((eye(9) - rm) * h * s) == hs(s * h))
                        check(out + inc - 2 * dot == hs(x - y))
                    pieces[pair] = (out, inc, dot, s * v != v * s)
                return pieces[pair][:3]

            for offsets in product(range(width), repeat=2):
                for left, right in rectangles(energies, width, offsets):
                    values = measure(left, right)
                    if left == right:
                        continue
                    total = [a + b for a, b in zip(total, values)]
                    seen = []
                    for lpart, rpart in trim(energies, width, left, right):
                        seen.extend(product(lpart, rpart))
                        values = measure(lpart, rpart)
                        trimmed = [a + b for a, b in zip(trimmed, values)]
                    check(sorted(seen) == sorted((i, j) for i, j in product(left, right)
                                                 if abs(energies[i] - energies[j]) <= width))
            check(any(value[3] for value in pieces.values()))
            exact = near = no_spill = arithmetic = 0
            for i, j in product(range(9), repeat=2):
                if min(energies[i], energies[j]) < 1:
                    continue
                gap = abs(energies[i] - energies[j])
                count = max(0, width - abs(width - gap))
                g = t[i, i] * t[j, j] * sq(h0[i, j])
                exact += count**2 * g
                if gap <= width:
                    no_spill += gap**2 * g
                    # tau=4 log 2, x=2 gap log 2, tau*gap=2x.
                    arithmetic += gap**2 * g * cosh_power(2**gap, 4)
                    near += (2**gap - Q(1, 2)**gap)**2 * g
            check(total[2] == exact)
            cap = (2**width - Q(1, 2)**width)**2
            check(trimmed[2] == no_spill)
            check(2 * arithmetic == trimmed[0] + trimmed[1])
            check(no_spill <= arithmetic <= cosh_power(2**width, 4) * no_spill)
            check(0 < near * width**2 <= cap * no_spill <= cap * exact)
            check(all(x <= y for x, y in zip(trimmed, total)))
            mass = hs(diag(*[int(e >= 1) for e in energies]) * t * h0)
            check(max(total[:2]) <= width**2 * mass)


def diagnostics():
    # TG158's F+L double counts endpoint budget. H increments both
    # phases. S has entries 1,2,3 across v, repeated for each q.
    h = zeros(9)
    for q, v in product(range(3), repeat=2):
        h[3 * ((q + 1) % 3) + (v + 1) % 3, 3 * q + v] = 1
    s = diag(*([1, 2, 3] * 3))
    out, inc, g = directed(s * h, h * s, 1)
    check(out == inc == 42 and g == 33)
    # All nonzero directed cells have positive collinear entries, so
    # the affinity is 33 exactly. F=42 and all edges are bad, L=42.
    check(all(a * b >= 0 for a, b in zip(s * h, h * s)))
    # Flat S saturates m despite zero compatible population on q=v.
    s = diag(*[int(i // 3 == i % 3) for i in range(9)])
    check(directed(s * h, h * s, 1) == (3, 3, 3))
    # A charged clock on three states, K=(I+t J)/(1+3t), t>0.
    # In the Fourier basis lambda=(1,z,z), and H cycles q. The two
    # moving edges have E_BC5/D=(z^-1-z)^2, tending to zero as t→0.
    for n in range(1, 40):
        z = Q(n, n + 3)
        lam = [1, z, z]
        d = e = 0
        for j in range(3):
            a, b = lam[(j + 1) % 3], lam[j]
            factor = (a / b - b / a)**2
            d += (a * b)**4 * factor
            e += (a * b)**4 * factor**2
        check(d > 0 and e / d == (1 / z - z)**2 < Q(36, n**2))


def two_clocks():
    """Uncut contact and phase loss coexist with a slow BC5 witness.

    K_t = t I + (1-t) J/3 on each clock, J all ones. Fourier states are
    indexed by (fast, slow). U rotates both clocks and V rotates the fast
    one. The sum of the two multiplication marks has charge one. Their
    matrix entries occupy disjoint edges. Use b=2, u=v=2, N=16.
    """
    def single(t):
        z = 1 + 2 * t**16
        return ((2 * t**8 + t**16) / z,
                2 * t**6 * (1 - t**2)**2 / z,
                2 * t**4 * (1 - t**2)**4 / z)

    r = Symbol("r", positive=True)
    g, d, e = [a + b for a, b in zip(single(r), single(1 - r))]
    # Evaluate the rational extensions after removing powers at zero.
    check(g.subs(r, 0) / 2 == Q(1, 2))
    check(cancel(d / r**2).subs(r, 0) == Q(8, 3))
    check(cancel(e / r**4).subs(r, 0) == Q(38, 3))
    check(cancel(e / (d * r**2)).subs(r, 0) == Q(19, 4))

    states = list(product(range(3), repeat=2))
    for n in (4, 5, 8, 16, 32, 64, 128, 256):
        t = Q(1, n)
        k = Matrix(3, 3, lambda i, j: t * int(i == j) + (1 - t) / 3)
        for left, right in states:
            weights = [k[left, j] * k[j, right] for j in range(3)]
            probs = [a / sum(weights) for a in weights]
            check(min(probs) >= Q(1, 12))
            # Conditional variance of a unit complex cube root. Adding
            # the slow mark leaves this fixed-slow conditional unchanged.
            check(3 * sum(probs[j] * probs[(j + 1) % 3]
                          for j in range(3)) >= Q(1, 4))

        def eigen(fast, slow):
            return (t if fast else 1) * (1 - t if slow else 1)

        z = sum(eigen(*state)**16 for state in states)
        mass = geom = contrast = acceleration = 0
        for fast, slow in states:
            a = eigen(fast, slow)
            for other in (((fast + 1) % 3, slow), (fast, (slow + 1) % 3)):
                b = eigen(*other)
                weight = (a * b)**8 / z
                factor = (a / b - b / a)**2
                mass += a**16 / z
                geom += weight
                contrast += factor * weight
                acceleration += factor**2 * weight
        check(mass == 2)
        check(geom == g.subs(r, t))
        check(contrast == d.subs(r, t))
        check(acceleration == e.subs(r, t))
        check(0 < acceleration / contrast <= 102 * t**2)


def coupled_sectors():
    """Strictly positive six-state counterexample with a visible twist.

    The two clock sectors now form a direct sum, coupled by r^20 J_6/6.
    The mark is the same unitary clock in each sector. U rotates both,
    V is identity. Scaling the Perron eigenvalue to one cancels in all
    period-16 traces. Test the original configuration matrices directly.
    """
    r = Symbol("r", positive=True)
    # At zero coupling the unnormalized numerators add. All exponents
    # in the trace stencil are positive, so perturbing by O(r^20) changes
    # every numerator by O(r^20). The partition tends to four.
    d = sum(2 * t**6 * (1 - t**2)**2 for t in (r, 1 - r))
    e = sum(2 * t**4 * (1 - t**2)**4 for t in (r, 1 - r))
    check(cancel(d / r**2).subs(r, 0) / 4 == 2)
    check(cancel(e / r**4).subs(r, 0) / 4 == Q(17, 2))
    check(cancel(e / (r**2 * d)).subs(r, 0) == Q(17, 4))

    for n in (4, 5, 8, 16, 32, 64, 128, 256):
        t = Q(1, n)
        lift = t**20
        k = Matrix(6, 6, lambda i, j: lift / 6)
        for sector, rate in enumerate((t, 1 - t)):
            for i, j in product(range(3), repeat=2):
                k[3 * sector + i, 3 * sector + j] += (
                    rate * int(i == j) + (1 - rate) / 3)
        rotate = Matrix(6, 6, lambda i, j: int(i // 3 == j // 3 and
                                                (i - j) % 3 == 1))
        check(min(k) > 0 and k * rotate == rotate * k)
        powers = {p: k**p for p in range(4, 17, 2)}
        z = powers[16].trace()
        twist = (rotate * powers[16]).trace()
        check(z == (1 + lift)**16 + 1 + 2 * (t**16 + (1 - t)**16))
        check(twist == (1 + lift)**16 + 1 - t**16 - (1 - t)**16)
        check(twist / z >= Q(1, 4))

        def seam(p):
            # Real part of Tr(K^p H K^(16-p) H*). The imaginary part
            # cancels by symmetry. A distinct phase has cosine -1/2.
            value = sum(powers[p][i, j] * powers[16 - p][j, i] *
                        (2 if i % 3 == j % 3 else -1)
                        for i, j in product(range(6), repeat=2)) / 2
            # In phase zero the sector block is I + lift J_2/2.
            # Both other phase blocks are diagonal with entries t,1-t.
            q = 16 - p
            expected = sum(((1 + lift)**p + 1) * x**q / 2 +
                           ((1 + lift)**q + 1) * x**p / 2 + x**16
                           for x in (t, 1 - t))
            check(value == expected)
            return value / z

        a, b, g, c, f = map(seam, (4, 6, 8, 10, 12))
        contrast = b + c - 2 * g
        acceleration = a + f - 4 * (b + c) + 6 * g
        check(0 < g < Q(3, 4))
        check(contrast > 0 and 0 < acceleration / contrast < 64 * t**2)

        # Refining the conditioning by the central sector can only
        # decrease mean conditional variance. Keep fast triples alone.
        prob = 0
        for left, right in product(range(3), repeat=2):
            weights = [k[left, j] * k[j, right] for j in range(3)]
            prob += sum(weights) * powers[14][right, left] / z
            check(min(weights) / sum(weights) >= Q(1, 12))
        check(prob >= Q(27, 448))


def cosh_power(base, n):
    """cosh(n log(base)) without floating point."""
    return (base**n + Q(1, base)**n) / 2


def quadratic_loss():
    # cosh(n x)-1 = n² integral_0^x (x-t) cosh(n t) dt
    #              ≤ n² cosh(n xmax) (cosh(x)-1).
    for n in range(1, 13):
        for top in (Q(17, 16), Q(3, 2), Q(2), Q(8)):
            for i in range(17):
                base = 1 + (top - 1) * Q(i, 16)
                loss = cosh_power(base, n) - 1
                check(0 <= loss <= n**2 * cosh_power(top, n) *
                      (cosh_power(base, 1) - 1))


def crossings():
    for width in range(1, 13):
        for start in range(-width, width + 1):
            for gap in range(3 * width + 1):
                adjacent = [abs((start - s) // width -
                                (start + gap - s) // width) == 1
                            for s in range(width)]
                count = sum(a and b for a, b in product(adjacent, repeat=2))
                check(count == max(0, width - abs(width - gap))**2)


if __name__ == "__main__":
    diagnostics()
    two_clocks()
    coupled_sectors()
    crossings()
    quadratic_loss()
    noncommuting()
    print(f"{checks} exact phase, exit and double crossing checks PASS")
