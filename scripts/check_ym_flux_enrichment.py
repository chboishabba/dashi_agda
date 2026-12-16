"""Exact finite transfer controls for DASHI TG106, PF1 and PF5.

Source: Docs/physics/YMClayP408PerronFlux20261213.md (b678a7bda).
These reversible chains and the enlarged score calculation are DASHI tests.
The scores are constructed on finite chains, not sampled Wilson derivatives.
"""
from itertools import combinations

from sympy import Matrix, diag, eye, ones, zeros


def check_psd(form):
    """All principal minors, including nonleading minors of singular forms."""
    assert form == form.T
    for size in range(1, form.rows + 1):
        for indices in combinations(range(form.rows), size):
            assert form.extract(indices, indices).det() >= 0


def bound(cost, pairing):
    """Optimize on the range only. Null directions must have zero pairing."""
    inverse = cost.pinv()
    assert cost * inverse * pairing == pairing
    return pairing.T * inverse * pairing


def enrichment(cost, pairing, split):
    """Orthogonalize in the clock-dependent cost, keeping the signed pairing."""
    a = cost[:split, :split]
    h = cost[:split, split:]
    d = pairing[:split, :]
    solve = a.pinv()
    assert a * solve * h == h
    residual = cost[split:, split:] - h.T * solve * h
    response = pairing[split:, :] - h.T * solve * d
    check_psd(residual)
    gain = bound(residual, response)
    check_psd(gain)
    assert bound(cost, pairing) == bound(a, d) + gain
    return gain


def transfer(weights):
    """Build a strictly positive reversible lazy walk with five states."""
    unit = ones(5, 1)
    degree = diag(*(weights * unit))
    pi = degree / sum(weights)
    t = (eye(5) + degree.inv() * weights) / 2
    assert min(t) > 0 and t * unit == unit and pi * t == t.T * pi
    check_psd(pi * t)
    center = eye(5) - unit * unit.T * pi
    g = center * Matrix([[1, 0, 1, 2], [0, 1, 2, 0], [0, 0, 1, 1],
                         [0, 0, 0, 1], [0, 0, 0, 0]])
    x = center * Matrix([[1, 2, 0], [0, 1, 1], [2, 0, 1],
                         [1, 2, 3], [0, 0, 0]])
    # Score at (i,j) is U(j) - (TU)(i). Choose U to represent <G,Tf>
    # by row covariance for every f. The rank-one term fixes the constant.
    u = (eye(5) - t**2 + unit * unit.T * pi).inv() * t * g
    fisher = zeros(4)
    dual = zeros(4, 5)
    for i in range(5):
        score = u - unit * (t * u)[i, :]
        assert t[i, :] * score == zeros(1, 4)
        joint = pi[i, i] * diag(*t[i, :])
        fisher += score.T * joint * score
        dual += score.T * joint
    assert dual == g.T * pi * t
    m = g.T * pi * g
    assert m * fisher != fisher * m
    d = g.T * pi * x
    # Both blocks contain redundancies, including a new column in the old span.
    mix = Matrix([[1, 0, 1, 1, 0, 1, 1], [0, 1, 2, 0, 0, 0, 0],
                  [0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 1, 1, 0]])
    for b in (1, 2, 5, 13):
        cost = m + fisher / b
        physical = pi * (eye(5) - t**(2 * b))
        full = bound(cost, g.T * pi)
        check_psd(physical - full)
        assert (physical == full) == (b == 1)
        gain = enrichment(cost, d, 2)
        assert gain.rank() == 2
        assert enrichment(mix.T * cost * mix, mix.T * d, 3) == gain
        assert bound(mix.T * cost * mix, mix.T * d) == x.T * full * x
        check_psd(x.T * physical * x - bound(cost, d))
        # Adding separate one-block bounds double counts shared directions.
        naive = bound(cost[:2, :2], d[:2, :]) + bound(cost[2:, 2:], d[2:, :])
        if b == 1:
            assert (x.T * physical * x - naive).is_positive_semidefinite is False


if __name__ == "__main__":
    for seed in (1, 2, 4):
        transfer(Matrix(5, 5, lambda i, j: 1 + (i*j + seed*(i+j)) % 7))
    print("PASS: 3 reversible chains × 4 clocks, full loss, rank-two gains, "
          "redundant blocks and double-count controls")
