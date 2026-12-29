#!/usr/bin/env python3
"""DASHI synthetic precision/closure oracle on Getenet et al. Table 2 constraints.
No actual co-coding values, source access, reliability or permissions asserted.
"""
from itertools import combinations, product
from collections import Counter

M = (101, 126, 146, 100, 115, 26, 15)
PAIRS = tuple(combinations(range(7), 2))
WIDTHS = (81, 27, 9, 3, 1)


def bounds(upper, value, depth):
    width = WIDTHS[depth]
    low = value // width * width
    return low, min(upper, low + width - 1)


def decide(lo, hi, threshold):
    if lo >= threshold:
        return True
    if hi < threshold:
        return False
    return None


def main():
    checks = queries = cold = shared = 0
    # Forward scan: no preferred threshold or answer. All queries in the
    # declared family are classified against the published interval.
    forward = Counter()
    for i, j in PAIRS:
        upper = min(45, M[i], M[j])
        for k in range(upper + 2):
            forward[decide(0, upper, k)] += 1
    assert forward == {True: 21, False: 21, None: 670}
    print("forward prior questions", sum(forward.values()), "closed", 42, "unresolved", 670)
    histogram = Counter()
    # One scalar consumer per pair: is co-coding count >= a declared threshold?
    # These are all counterfactual feasible values, not observed coding data.
    for i, j in PAIRS:
        upper = min(45, M[i], M[j])
        for value in range(upper + 1):
            max_depth = 0
            for threshold in range(upper + 2):
                queries += 1
                earlier = []
                for depth in range(len(WIDTHS)):
                    lo, hi = bounds(upper, value, depth)
                    assert lo <= value <= hi
                    if earlier:
                        prev_lo, prev_hi = earlier[-1]
                        assert prev_lo <= lo <= hi <= prev_hi
                    expected = {x >= threshold for x in range(lo, hi + 1)}
                    result = decide(lo, hi, threshold)
                    assert (result is None) == (len(expected) != 1)
                    if result is not None:
                        assert expected == {result} and result == (value >= threshold)
                        # First sufficient depth in this declared nested chart.
                        assert all(a < threshold <= b for a, b in earlier)
                        cold += depth
                        max_depth = max(max_depth, depth)
                        histogram[depth] += 1
                        break
                    earlier.append((lo, hi))
                    checks += 1
                else:
                    raise AssertionError('exact depth must settle the threshold')
            # Pull a prefix increment once and reference for every later question.
            # Cost units = one certified next-prefix response, not labor/time.
            shared += max_depth
    assert sum(histogram.values()) == queries
    print('threshold cases', queries, 'insufficient prefix certificates', checks)
    print('first sufficient depth histogram', dict(sorted(histogram.items())))
    print('cold prefix increments', cold, 'shared prefix increments', shared)

    # Reporting precision and warrant are independent. An unbounded error
    # model allows every report in every hidden state, even exact digits.
    # With an independently warranted absolute-error cap, preserve ALL
    # compatible values; neither matching a preferred answer nor appearing
    # precise discharges the warrant. These are synthetic fault models.
    scenarios = stopped = unresolved = contradiction = 0
    for upper in (15, 26, 45):
        prior = set(range(upper + 1))
        for a, b in product(range(upper + 1), repeat=2):
            for cap in (None, 0, 1, 3):
                live = {x for x in prior if cap is None or
                        (abs(x-a) <= cap and abs(x-b) <= cap)}
                assert live <= prior
                if cap is None:
                    assert live == prior
                for threshold in range(upper + 2):
                    scenarios += 1
                    outcomes = {x >= threshold for x in live}
                    if not live:
                        contradiction += 1
                    elif len(outcomes) == 1:
                        stopped += 1
                    else:
                        unresolved += 1
                    # Preference flip cannot change the compatible set.
                    for preferred in (False, True):
                        same = {x for x in prior if cap is None or
                                (abs(x-a) <= cap and abs(x-b) <= cap)}
                        assert same == live
    assert stopped + unresolved + contradiction == scenarios
    print('report/consumer cases', scenarios, 'closed', stopped,
          'unresolved', unresolved, 'empty/reopen', contradiction)

    # Concrete research-frame revision: a broad question can be closed
    # while a newly declared, narrower question is still unresolved.
    assert decide(0, 45, 0) is True
    assert decide(0, 45, 1) is None
    assert decide(27, 45, 27) is True
    assert decide(27, 45, 40) is None
    # Retain both directions of evidence. Toy selective adjudication discards
    # an equally warranted report when preference is flipped.
    for report in (False, True):
        retain = lambda preference: report == preference
        assert retain(False) != retain(True)
    # The threshold profile determines an interval hull, not arbitrary
    # nonconvex live support. New exact-equality questions may distinguish.
    sparse, filled = {0, 2}, {0, 1, 2}
    assert all({x >= k for x in sparse} == {x >= k for x in filled}
               for k in range(4))
    assert {x == 1 for x in sparse} != {x == 1 for x in filled}
    print('PASS: reuse, consumer reopening, preference-flip and hull negative controls')

if __name__ == '__main__':
    main()
