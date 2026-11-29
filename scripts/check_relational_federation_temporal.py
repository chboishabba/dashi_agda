"""Synthetic time-expanded accounting; not a calibrated LES or proof kernel."""
from itertools import product
import json
import sympy as sp


def period(start, flows, incoming, outgoing, floors):
    # Sites 0/1 and explicit in-transit store 2.
    if min(start + incoming + outgoing + floors) < 0:
        raise ValueError('negative quantity')
    end = [a + b - c for a, b, c in zip(start, incoming, outgoing)]
    for src, dst, amount in flows:
        if not (0 <= src < 3 and 0 <= dst < 3 and amount >= 0):
            raise ValueError('edge')
        end[src] -= amount
        end[dst] += amount
    if any(min(a, b) < f for a, b, f in zip(start, end, floors)):
        raise ValueError('local floor')
    return tuple(end)


def trace(start, windows, require_delivered=False):
    state, clock = start, 0
    for t0, t1, claimed, flows, incoming, outgoing, floors in windows:
        if t0 != clock or t1 <= t0 or claimed != state:
            raise ValueError('carryover or clock')
        state = period(state, flows, incoming, outgoing, floors)
        clock = t1
    if require_delivered and state[2] != 0:
        raise ValueError('in transit')
    return state


def finance(cash, debt, service, grants, draw, pay, cost, reserve, due):
    if min(cash, debt, service, grants, draw, pay, cost, reserve, due) < 0:
        raise ValueError('negative finance')
    end_cash = cash + service + grants + draw - pay - cost
    end_debt = debt + draw - pay
    if min(cash, end_cash) < reserve or pay < due or end_debt < 0:
        raise ValueError('reserve or maturity')
    return end_cash, end_debt


def run():
    counts = dict(symbolic=0, material=0, finance=0, refused_finance=0, negative=0)
    a, b, c, i, j, o, p = sp.symbols('a b c i j o p')
    expr = (a + i + j - c - o - p).subs(a, b + o - i).subs(b, c + p - j)
    assert sp.expand(expr) == 0
    counts['symbolic'] += 1
    for source, dest, send, arrive, replenish, consume in product(range(5), repeat=6):
        if send > source or arrive > send or consume > dest + arrive:
            continue
        start = (source, dest, 0)
        w0 = (0, 1, start, ((0, 2, send),), (replenish, 0, 0), (0, 0, 0), (0, 0, 0))
        mid = (source + replenish - send, dest, send)
        w1 = (1, 2, mid, ((2, 1, arrive),), (0, 0, 0), (0, consume, 0), (0, 0, 0))
        end = trace(start, (w0, w1), require_delivered=send == arrive)
        assert end == (source + replenish - send, dest + arrive - consume, send - arrive)
        assert sum(start) + replenish == sum(end) + consume
        counts['material'] += 1
    for cash, debt, earned, draw, pay, cost, reserve, due in product(range(3), repeat=8):
        expected = (cash + earned + draw - pay - cost, debt + draw - pay)
        valid = cash >= reserve and expected[0] >= reserve and expected[1] >= 0 and pay >= due
        try:
            mid = finance(cash, debt, earned, 0, draw, pay, cost, reserve, due)
        except ValueError:
            assert not valid
            counts['refused_finance'] += 1
            continue
        assert valid and mid == expected
        end = finance(*mid, 1, 0, 0, 0, 1, reserve, 0)
        assert cash + earned + draw + 1 == end[0] + pay + cost + 1
        assert debt + draw == end[1] + pay
        counts['finance'] += 1
    start = (4, 0, 0)
    w0 = (0, 1, start, ((0, 2, 3),), (0, 0, 0), (0, 0, 0), (0, 0, 0))
    def w1(mid, t=1, q=2, amount=3, floors=(0, 0, 0)):
        return (t, q, mid, ((2, 1, amount),), (0, 0, 0), (0, 0, 0), floors)
    bad = [
        lambda: trace(start, (w0, w1((1, 3, 0)))),  # same sum, wrong site
        lambda: trace(start, (w0, w1((1, 0, 3), t=2, q=3))),
        lambda: trace(start, (w0, w1((1, 0, 3), q=1))),
        lambda: trace(start, (w0, w1((1, 0, 3), amount=4))),
        lambda: trace(start, (w0, w1((1, 0, 3), amount=2)), True),
        lambda: trace(start, (w0, w1((1, 0, 3), floors=(2, 0, 0)))),
        lambda: finance(0, 0, 0, 0, 1, 1, 0, 1, 0),
        lambda: finance(4, 2, 0, 0, 0, 1, 0, 0, 2),
        lambda: finance(4, 0, 0, 0, 0, 1, 0, 0, 0),
    ]
    for test in bad:
        try:
            test()
        except ValueError:
            counts['negative'] += 1
        else:
            raise AssertionError('accepted invalid trajectory')
    return counts


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
