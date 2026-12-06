"""Bounded synthetic LES network incidence checks; no runtime or kernel claim."""
from dataclasses import dataclass, replace
from itertools import product
import json
import sympy as sp


@dataclass(frozen=True)
class Edge:
    key: str
    sender: str
    receiver: str
    amount: int
    unit: str = "phosphorus_g"
    window: int = 0


@dataclass(frozen=True)
class Row:
    site: str
    opening: int
    outside_in: int
    outside_out: int
    closing: int
    transformed: int
    residual: int
    site_input: int
    site_export: int
    unit: str = "phosphorus_g"
    window: int = 0


def account(nodes, edges, rows, unit="phosphorus_g", window=0):
    if len(set(nodes)) != len(nodes) or len(rows) != len(nodes):
        raise ValueError("node census")
    if {r.site for r in rows} != set(nodes):
        raise ValueError("row census")
    if len({e.key for e in edges}) != len(edges):
        raise ValueError("duplicate transfer")
    ins = dict.fromkeys(nodes, 0)
    outs = dict.fromkeys(nodes, 0)
    for e in edges:
        if (e.sender not in outs or e.receiver not in ins or e.amount < 0
                or (e.unit, e.window) != (unit, window)):
            raise ValueError("edge scope")
        outs[e.sender] += e.amount
        ins[e.receiver] += e.amount
    for r in rows:
        amounts = (r.opening, r.outside_in, r.outside_out, r.closing,
                   r.transformed, r.residual, r.site_input, r.site_export)
        if min(amounts) < 0 or (r.unit, r.window) != (unit, window):
            raise ValueError("row scope")
        if (r.site_input != r.outside_in + ins[r.site] or
                r.site_export != r.outside_out + outs[r.site]):
            raise ValueError("incidence split")
        if r.opening + r.site_input != (r.site_export + r.closing
                                       + r.transformed + r.residual):
            raise ValueError("site balance")
    left = sum(r.opening + r.outside_in for r in rows)
    right = sum(r.outside_out + r.closing + r.transformed + r.residual for r in rows)
    return left, right, tuple((r.site, r.residual) for r in rows)


def fixture(nodes, edges, opening, external_out, residual):
    rows = []
    for j, site in enumerate(nodes):
        incoming = sum(e.amount for e in edges if e.receiver == site)
        outgoing = sum(e.amount for e in edges if e.sender == site)
        transformation = j % 2
        requirement = external_out[j] + outgoing + residual[j] + transformation
        external_in = max(0, requirement - opening[j] - incoming)
        closing = opening[j] + incoming + external_in - requirement
        rows.append(Row(site, opening[j], external_in, external_out[j], closing,
                        transformation, residual[j], external_in + incoming,
                        external_out[j] + outgoing))
    return tuple(rows)


def run():
    counts = dict(symbolic=0, network=0, parallel_cycle=0, negative=0)
    nodes = ("a", "b", "c")
    pairs = tuple(product(nodes, repeat=2))
    # Incidence matrix: one -1 and one +1 per nonloop edge; loop cancels.
    incidence = sp.zeros(3, len(pairs))
    for k, (a, b) in enumerate(pairs):
        incidence[nodes.index(a), k] -= 1
        incidence[nodes.index(b), k] += 1
    amounts = sp.Matrix(sp.symbols("x:9"))
    assert (sp.ones(1, 3) * incidence * amounts)[0] == 0
    counts["symbolic"] += 1
    for mask in product((0, 1), repeat=9):
        edges = tuple(Edge(str(k), a, b, bit) for k, ((a, b), bit)
                      in enumerate(zip(pairs, mask)) if bit)
        for opening in product((0, 2), repeat=3):
            for residual in product((0, 1), repeat=3):
                rows = fixture(nodes, edges, opening, (1, 0, 2), residual)
                left, right, retained = account(nodes, edges, rows)
                assert left == right
                assert retained == tuple(zip(nodes, residual))
                counts["network"] += 1
    edges = (Edge("ab1", "a", "b", 4), Edge("ab2", "a", "b", 3),
             Edge("bc", "b", "c", 5), Edge("ca", "c", "a", 2),
             Edge("bb", "b", "b", 1))
    rows = fixture(nodes, edges, (10, 2, 3), (0, 1, 2), (1, 2, 3))
    left, right, retained = account(nodes, edges, rows)
    assert left == right and retained == (("a", 1), ("b", 2), ("c", 3))
    counts["parallel_cycle"] += 1
    negatives = (
        (nodes, edges + (edges[0],), rows),
        (nodes, (replace(edges[0], unit="water_L"),) + edges[1:], rows),
        (nodes, (replace(edges[0], window=1),) + edges[1:], rows),
        (nodes, (replace(edges[0], receiver="z"),) + edges[1:], rows),
        (nodes, (replace(edges[0], amount=5),) + edges[1:], rows),
        (nodes, edges, rows[:-1]),
        (nodes, edges, (replace(rows[0], closing=rows[0].closing + 1),) + rows[1:]),
        (nodes, edges, (replace(rows[0], window=1),) + rows[1:]),
        (nodes, edges, (replace(rows[0], residual=-1),) + rows[1:]),
        (("a", "a", "c"), edges, rows),
    )
    for args in negatives:
        try:
            account(*args)
        except ValueError:
            counts["negative"] += 1
        else:
            raise AssertionError("invalid ledger accepted")
    return counts


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))
