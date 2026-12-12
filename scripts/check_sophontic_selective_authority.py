"""Finite mirror of the nine-position authority weld. No biological fit or kernel acceptance."""
from itertools import product

CELLS = tuple(range(9))

def read(weight, gates, cell):
    return weight if gates[cell] else 0

def edit(gates, cell, value):
    return gates[:cell] + (value,) + gates[cell + 1:]

def probe(weight, gates):
    # A granted cell reveals the base weight. Reinforcement reveals gates,
    # including when the base weight was zero.
    return (read(weight, edit(gates, 0, True), 0),
            tuple(read(weight + 1, gates, c) for c in CELLS))

def main():
    signatures = {}
    edits = frames = 0
    for weight in range(3):
        for gates in product((False, True), repeat=9):
            witness = probe(weight, gates)
            assert witness not in signatures
            signatures[witness] = (weight, gates)
            for c, value in product(CELLS, (False, True)):
                changed = edit(gates, c, value)
                assert changed[c] == value
                assert read(weight, changed, c) == (weight if value else 0)
                assert edit(changed, c, gates[c]) == gates
                edits += 1
                for k in CELLS:
                    if k != c:
                        assert changed[k] == gates[k]
                        assert read(weight, changed, k) == read(weight, gates, k)
                        frames += 1
    # Current zero is ambiguous even with equal gates or equal stored weight.
    on = (True,) * 9
    released = edit(on, 1, False)
    assert read(2, released, 1) == read(0, on, 1) == 0
    assert read(2, released, 4) == 2 != read(0, on, 4)
    assert read(0, released, 1) == read(0, on, 1)
    assert read(1, released, 1) != read(1, on, 1)
    # Mirror the existing finite Branch.marginalDecision and
    # Regulation.regulatedDecision tables; not an appraisal oracle.
    decisions = {"directRoute": True, "exploratoryRoute": True,
                 "duplicateBlockedRoute": False, "attractiveDeadEnd": False}
    histories = ("noDeformation", "branchHoarding", "prematureClosure")
    regulated = 0
    for gates, c, history, branch in product(product((False, True), repeat=9), CELLS, histories, decisions):
        next_gates = edit(gates, c, decisions[branch])
        assert next_gates[c] == decisions[branch]
        assert all(next_gates[k] == gates[k] for k in CELLS if k != c)
        regulated += 1
    assert edit((False,) * 9, 1, decisions["exploratoryRoute"])[1]
    assert not edit(on, 1, decisions["attractiveDeadEnd"])[1]
    print(f"{regulated} governed finite branch updates; two-sided controls PASS")
    print(f'{len(signatures)} distinct future signatures; {edits} reversible edits; {frames} off-target frame checks; zero-weight control PASS')

if __name__ == '__main__':
    main()
