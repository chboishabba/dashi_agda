"""DASHI extension of 60658254. See Docs/proofs/GliderConsumer.md.
Use the original JMD FRACTRAN fixture, compiler and Life gas meter.
"""
from collections import Counter, defaultdict
from itertools import product
from math import prod, comb
from check_glider_shtuka import P, F, charges, Pattern, lane, literal
from ssp15_life_pattern_20261212 import run

assert F == ((17, 6), (7, 13), (5, 2), (3, 7), (11, 5))
assert P[:7] == (2, 3, 5, 7, 11, 13, 17)
HALT = len(F)


def integer(e):
    return prod(q**v for q, v in zip(P, e))


def step(n):
    if n <= 0:
        raise ValueError("positive inputs only")
    for i, (a, b) in enumerate(F):
        if n % b == 0:
            return i, n//b*a
    return HALT, n


def preimages(y):
    for i, (a, b) in enumerate(F + ((1, 1),)):
        if y % a == 0 and step(y//a*b) == (i, y):
            yield y//a*b


def normal(e):
    a, b, c, d, f, g, h = e[:7]
    m = min(a, b)
    counts = m, g, a-m, d+g, c+a-m
    end = (0, b-m+d+g, 0, 0, f+c+a-m, 0, h+m, *e[7:])
    return end, counts


def terminal_sources(A, B, H):
    # Final orders at 11,3,17. Passive coordinates copy unchanged.
    for m in range(H+1):
        for k in range(A+1):
            for r in range(1 if k else B+1):
                for g in range(B-r+1):
                    for c in range(A-k+1):
                        yield m+k, m+r, c, B-r-g, A-k-c, g, H-m


def size(A, B, H):
    return (H+1)*((A+1)*comb(B+2, 2)+(B+1)*comb(A+1, 2))


def arithmetic():
    def active(n):
        return tuple(int(n % q == 0) for q in P[:7])
    assert charges(active(6)) == charges(active(33))
    assert [integer(normal(active(n))[0]) for n in (6, 33)] == [17, 33]
    hist = Counter()
    moving = 0
    for e in product(range(3), repeat=7):
        y = integer(e)
        xs = list(preimages(y))
        hist[len(xs)] += 1
        moving = max(moving, sum(x != y for x in xs))
        # Larger valuations only change multiplicities, never branch support.
        z = integer(tuple(8 if v == 2 else v for v in e))*19**3
        assert [step(x)[0] for x in xs] == [step(x)[0] for x in preimages(z)]
    assert hist == {0: 420, 1: 1057, 2: 522, 3: 180, 4: 8}
    assert moving == 3 and list(preimages(561)) == [198, 1309, 255, 561]
    print("output strata", sorted(hist.items()), "moving max", moving)
    for e in product(range(5), repeat=7):
        n = integer(e)
        end, counts = normal(e)
        assert charges(e) == charges(end)
        assert sum(counts) == 2*e[0]+2*e[5]+e[3]+e[2]-min(e[0], e[1])
        for i, count in enumerate(counts):
            for _ in range(count):
                j, n = step(n)
                assert i == j
        assert step(n) == (HALT, integer(end))
    for A, B, H in product(range(7), repeat=3):
        xs = set(terminal_sources(A, B, H))
        assert len(xs) == size(A, B, H)
        for e in xs:
            assert normal(e)[0] == (0, B, 0, 0, A, 0, H)
    # For each conserved pair U,V the whole finite weighted shift block
    # consists of all decompositions of U-h and V-h in three registers.
    for U, V in product(range(7), repeat=2):
        states = set()
        for h in range(min(U, V)+1):
            for e in terminal_sources(U-h, V-h, h):
                states.add(integer(e))
        assert len(states) == sum(comb(U-h+2, 2)*comb(V-h+2, 2)
                                  for h in range(min(U, V)+1))
        power = {x: x for x in states}
        for k in range(2*(U+V)+1):
            assert set(power.values()) <= states
            assert max(Counter(power.values()).values()) <= 2*(k+1)**4
            power = {x: step(y)[1] for x, y in power.items()}
        assert len(set(power.values())) == min(U,V)+1
    print("trajectory checks", 5**7, "terminal fibres", 7**3)


def physical_cost():
    pattern = Pattern.compile(F)
    width = max(len(t) for t, _ in pattern.rails)
    assert pattern.pitch > 2*pattern.ticks+12*width+12
    table = {}
    for w in range(width+1):
        t = tuple((i, 1) for i in range(w))
        for mask in product((0, 1), repeat=w):
            _, _, gas, ok = run(lane(t, mask), pattern.ticks, 10**9)
            assert ok
            table[mask] = gas

    def cost(bits):
        return sum(table[tuple(bits[i] == b for i, b in term)]
                   for term, _ in pattern.rails)

    for n in (1, 6, 13, 2, 7, 5, 78):
        bits = tuple(int(n % p == 0) for p in P)
        _, ticks, gas, ok = run(pattern.initial(bits), pattern.ticks, cost(bits))
        assert ok and ticks == pattern.ticks and gas == cost(bits)
    return cost


def observers():
    cost = physical_cost()
    cache = {}
    groups = defaultdict(lambda: defaultdict(list))
    for bits in product((0, 1), repeat=15):
        n = integer(bits)
        rule, y = step(n)
        j, out = literal(bits)
        assert (rule, y) == (j, integer(out))
        end, counts = normal(bits)
        final = integer(end)
        cache[bits] = cost(bits)
        row = dict(source=n, rule=rule, halted=rule == HALT,
                   charges=charges(bits), gas=cache[bits], terminal=final,
                   steps=sum(counts), word=counts, future=normal(out)[1])
        for key, value in [('output', y), ('terminal', final),
                           ('output+gas', (y, row['gas'])), ('terminal+gas', (final, row['gas'])),
                           ('charges', charges(bits)), ('output+halt', (y, rule == HALT))]:
            groups[key][value].append(row)
    for key, fibres in groups.items():
        # Per-key rank of each distinct consumer answer gives the optimal tag.
        widths = Counter()
        for value, rows in fibres.items():
            for name in rows[0]:
                answers = sorted({r[name] for r in rows})
                widths[name] = max(widths[name], len(answers))
                tags = {x: i for i, x in enumerate(answers)}
                for row in rows:
                    assert answers[tags[row[name]]] == row[name]
        assert widths['source'] == {'output': 3, 'terminal': 12, 'charges': 18,
                                    'output+halt': 3, 'output+gas': 1,
                                    'terminal+gas': 1}[key]
        assert widths['charges'] == 1
        if key == 'output':
            assert widths['future'] == 1 and widths['gas'] == 3
        if key == 'charges':
            assert widths['terminal'] == 3
        print(key, len(fibres), dict(widths))
        if key in ('output+gas', 'terminal+gas'):
            assert len(fibres) == 32768
    assert len(groups['output']) == 27648 and len(groups['terminal']) == 9984
    # Decoder gets only final integer and first-board gas. Candidate source
    # generation uses the inverse normal form, independently of group rows.
    from functools import lru_cache

    @lru_cache(None)
    def inverse(y):
        orders = []
        for q in P:
            v = 0
            while y % q == 0:
                y //= q
                v += 1
            orders.append(v)
        assert y == 1 and all(orders[i] == 0 for i in (0, 2, 3, 5))
        result = {}
        for active in terminal_sources(orders[4], orders[1], orders[6]):
            bits = active + tuple(orders[7:])
            if max(bits) <= 1:
                gas = cache[bits]
                assert gas not in result
                result[gas] = integer(bits)
        return result

    for (final, gas), rows in groups['terminal+gas'].items():
        assert inverse(final)[gas] == rows[0]['source']
    assert len(set(cache.values())) == 1129
    print('gas alone', len(set(cache.values())))
    for j in range(24):
        rounded = {(final, gas >> j) for final, gas in groups['terminal+gas']}
        if len(rounded) < 32768:
            assert j == 9 and len(rounded) == 32767
            print('first failed dyadic gas bin', 2**j, 'distinct', len(rounded))
            for final, rows in groups['terminal'].items():
                pair = {}
                for r in rows:
                    key = r['gas'] >> j
                    if key in pair:
                        print('collision', final, pair[key], (r['source'], r['gas']))
                        break
                    pair[key] = (r['source'], r['gas'])
                else:
                    continue
                break
            break
    assert sorted((r['source'], r['gas']) for r in groups['output'][187]) == [
        (66, 3264880), (85, 1998880), (187, 1972640)]
    print("187", [(r['source'], r['gas']) for r in groups['output'][187]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    arithmetic()
    observers()
