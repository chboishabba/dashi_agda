#!/usr/bin/env python3
"""Render the TG172 two-face experiment. Run with --check to test the saved SVG.

DASHI extension of Docs/physics/YMClayP408MidpointVirial20261214.md MV1
and YMClayP408LocalAcceleration20261214.md LA1. Wilson action, K. Wilson,
Phys. Rev. D 10 (1974), DOI 10.1103/PhysRevD.10.2445. Finite diagnostic only.
"""
import argparse
from html import escape
from pathlib import Path
from xml.etree import ElementTree

import numpy as np

OUT = Path(__file__).resolve().parents[1] / "Artifacts/ym-terminal-frontier/TG172SignedResponse.svg"
INK, MUTED, BLUE, RUST, BG = "#142e43", "#385366", "#006963", "#a73a17", "#faf9f4"


def relative_modes(v, a):
    """Solve E c = q D c for both real directions, without inverting D."""
    lower = np.linalg.cholesky(v)
    half = np.linalg.solve(lower, a)
    q, basis = np.linalg.eigh(np.linalg.solve(lower, half.T).T)
    c = np.linalg.solve(lower.T, basis)
    c *= np.where(c[0] < 0, -1, 1)
    np.testing.assert_allclose(c.T @ v @ c, np.eye(2), atol=1e-10)
    np.testing.assert_allclose(a @ c, (v @ c) * q, atol=1e-10)
    return q, c


def render(data, controls):
    g, v, a = (np.asarray(data[key]) for key in ("G", "D", "E"))
    for matrix, n in ((g, 3), (v, 2), (a, 2)):
        assert matrix.shape == (n, n) and np.isfinite(matrix).all()
        np.testing.assert_allclose(matrix, matrix.T, atol=1e-12)
        assert np.linalg.eigvalsh(matrix).min() >= -1e-12
    q, c = relative_modes(v, a)
    contrast = np.array([1., -1.])
    direct = contrast @ a @ contrast
    tr = np.trace(g)
    cross = 2 * np.triu(g, k=1).sum()
    np.testing.assert_allclose(g.sum(), tr + cross, atol=1e-13)
    assert cross < 0 and tr > 0 and direct > 0
    np.testing.assert_allclose(g.sum(), direct, atol=1e-7, rtol=0)
    s = ['<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="1710" '
         'viewBox="0 0 1200 1710" role="img" aria-labelledby="title desc">',
         '<title id="title">How much acceleration survives cancellation?</title>',
         f'<desc id="desc">Finite SU(2) diagnostic. Signed pairings cancel {-100*cross/tr:.2f}% '
         f'of the separate squares. The smallest squared acceleration at unit squared '
         f'contrast is {q[0]:.5g} for restricted endpoints. This restriction fails the reflection '
         'identity. Using all endpoints restores the identity at 24 and 48 nodes per link. '
         'No continuum bound follows.</desc>',
         '<style>text{font-family:DejaVu Sans, sans-serif}</style>']

    def label(x, y, body, size=19, color=INK, bold=False, align="start"):
        weight = 700 if bold else 400
        s.append(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" '
                 f'font-weight="{weight}" text-anchor="{align}">{escape(body)}</text>')

    def box(x, y, width, height, color):
        s.append(f'<rect x="{x}" y="{y}" width="{width:.4f}" height="{height}" fill="{color}"/>')

    def line(x1, y1, x2, y2, color=INK, width=2):
        s.append(f'<path d="M{x1} {y1} L{x2} {y2}" stroke="{color}" stroke-width="{width}"/>')

    box(0, 0, 1200, 1710, BG)
    box(0, 0, 1200, 125, INK)
    label(45, 40, "DASHI    /    YANG–MILLS     •     TG172     /     SU(2)    /    120 NODES PER LINK, FOUR ENDPOINT STATES", 17, "#9ee7dc", True)
    label(43, 94, "How much acceleration survives cancellation?", 40, "white", True)
    label(45, 175, "1    Follow two squares that share a moving edge", 26, INK, True)
    for i, side in enumerate(("Left", "Right")):
        x = 62 + 120 * i
        box(x, 205, 120, 108, "#e0f1ef" if i == 0 else "#ebeaf4")
        for y in (205, 313):
            line(x, y, x+120, y)
        label(x+60, 266, side, 19, INK, True, "middle")
    for x, color, width in [(62, INK, 2), (182, RUST, 8), (302, BLUE, 8)]:
        line(x, 204, x, 314, color, width)
    label(182, 343, "U", 18, RUST, True, "middle")
    label(302, 343, "V", 18, BLUE, True, "middle")
    label(370, 215, "Each square measures the rotation around its boundary. Changing U")
    label(370, 244, "affects both readings. Subtract the right reading from the left.")
    label(370, 281, "Fix both endpoints and average over the paths between them.", 19, INK, True)
    label(370, 312, "Take five readings. Contrast is the second minus the fourth.")
    label(370, 341, "Block acceleration is the first plus the last minus twice the middle.")
    label(45, 397, "How the two-step block forms", 21, INK, True)
    label(45, 436, "At each of three successive times, take")
    label(45, 465, "the sum of the two neighbours minus")
    label(45, 494, "twice the reading at that time.")
    label(45, 531, "Double the middle result, then add.", 19, BLUE, True)
    stencil = np.array([[1,-2,1,0,0],[0,2,-4,2,0],[0,0,1,-2,1]])
    np.testing.assert_array_equal(stencil.sum(axis=0), [1,0,-2,0,1])
    for j in range(5):
        label(707+94*j, 395, f"Time {j+1}", 16, MUTED, True, "middle")
    for i, name in enumerate(("First × 1", "Middle × 2", "Last × 1", "Block")):
        y = 429 + 36*i
        label(636, y, name, 17, INK, i == 3, "end")
        for j, weight in enumerate(stencil[i] if i < 3 else stencil.sum(axis=0)):
            x = 707+94*j
            box(x-44, y-23, 88, 31, INK if i == 3 else "#f8e0d4" if weight < 0 else "#e0f1ef" if weight else "#eff0ed")
            label(x, y, f"{weight:+d}" if weight else "0", 18, "white" if i == 3 else INK, True, "middle")
    s.append('<g transform="translate(0 200)">')
    line(45, 369, 1155, 369, "#bdcccf")
    label(45, 412, "2    Add the three responses before squaring", 26, INK, True)
    label(45, 448, "Pair the responses at the same endpoints. Each distinct pair appears twice, once in each order.")
    names = ["Magnetic", "Mixed", "Residual"]
    for i, name in enumerate(names):
        label(115, 535 + i*56, name, 17, INK, True, "end")
        label(197 + i*139, 488, name, 17, INK, True, "middle")
        for j, value in enumerate(g[i]):
            x, y = 129 + j*139, 499 + i*56
            box(x, y, 136, 53, "#fae1d5" if value < 0 else "#dceeed")
            label(x+68, y+35, f"{value:+.5g}", 18, RUST if value < 0 else BLUE, True, "middle")
    label(590, 493, f"{-100*cross/tr:.3f}% of the separate squares cancels out", 21, RUST, True)
    for i, (title, val) in enumerate((("Separate squares", tr), ("Cross terms", cross), ("Signed total", g.sum()))):
        y = 532 + 52*i
        label(590, y, title, 18, INK, i == 2)
        label(1148, y, f"{val:.6g}", 19, INK, True, "end")
        box(590, y+10, 550, 8, "#e0e6e5")
        box(590, y+10, 550*abs(val)/tr, 8, RUST if val < 0 else BLUE)
    label(45, 704, "Magnetic measures the spatial force. Mixed couples the two sides in time. Residual keeps the corrections.", 18, MUTED)
    label(45, 734, f"Direct squared acceleration is {direct:.6g}. Its difference from the signed total is {abs(direct-g.sum()):.3g} under numerical integration.", 18, MUTED)
    line(45, 763, 1155, 763, "#bdcccf")
    label(45, 805, "3    Which combination has the least acceleration?", 26, INK, True)
    label(45, 844, "Allow any weighted sum of the two readings. Set mean squared contrast to one for a fair comparison.")
    for i, kind in enumerate(("Minimum", "Maximum")):
        y = 889 + i*43
        label(45, y, kind, 19, INK, True)
        label(192, y, f"{c[0,i]:.4g} × left  {c[1,i]:+.4g} × right", 19)
        box(580, y-16, 403, 18, "#dce6e6")
        box(580, y-16, 403*q[i]/q[-1], 18, BLUE)
        label(1148, y, f"{q[i]:.6g}", 20, INK, True, "end")
    dual, _ = relative_modes(v, data["dual"])
    assert np.all(dual <= q + 1e-10)
    label(45, 980, f"Five tests using only the path endpoints give a lower estimate of {dual[0]:.6g} for the minimum in this sample.", 18, MUTED)
    line(45, 1012, 1155, 1012, "#bdcccf")
    label(45, 1054, "4    What changes when every endpoint is included?", 26, INK, True)
    label(45, 1095, "For the full sum, pairing the centre reading J with acceleration Y must reproduce the contrast matrix D.")
    label(45, 1126, "Four endpoint states break this identity. Now use the same grid inside the path and at both ends.", 19, RUST, True)
    mismatch = np.linalg.norm(data["insertions"][:, 1].T @ data["A"] - v)
    assert mismatch > 1e-4
    rows = [("120 nodes, 4 endpoint states", q[0], dual[0], mismatch)]
    for n, control in controls:
        low = control["direct_ratios"][0]
        bound = control["dual_ratios"][0]
        assert 0 < bound <= low and control["defect"] < 1e-13
        rows.append((f"{n} nodes, all {n*n:,} states", low, bound, control["defect"]))
    for i, row in enumerate([("Grid per link", "Direct minimum", "Five tests", "Error ‖JᵀY − D‖")]+rows):
        y = 1173 + 37*i
        if i:
            box(45, y-25, 1110, 34, "#fae1d5" if i == 1 else "#dceeed")
        for j, (x, value) in enumerate(zip((57, 635, 877, 1140), row)):
            word = value if isinstance(value, str) else format(value, ".3g" if j == 3 else ".6g")
            label(x, y, word, 18, INK, i == 0, "end" if j else "start")
    label(45, 1320, "The error falls to rounding noise. The two full grids also change the interior sampling, so their minima", 18, MUTED)
    label(45, 1347, "do not isolate the effect of the endpoints or establish convergence.", 18, MUTED)
    s.append('</g><g transform="translate(0 610)">')
    box(0, 961, 1200, 139, INK)
    label(45, 996, "These are squared accelerations in lattice units. The physical gap remains open.", 22, "white", True)
    label(45, 1032, "Two moving links, fixed exterior, β = 1, pads of 1 and 2 steps. Each endpoint pair is weighted by the squared", 18, "#e0f1ef")
    label(45, 1060, "path kernel. The full gauge projection and uniform control as the grid shrinks are still required.", 18, "#e0f1ef")
    label(45, 1086, "DASHI   /   TG152 MV1   •   TG145 LA1   •   check_ym_tg172_wilson.py", 14, "#9ee7dc")
    s.append("</g></svg>")
    svg = "\n".join(s) + "\n"
    ElementTree.fromstring(svg)
    return svg


if __name__ == "__main__":
    from check_ym_tg172_wilson import block, stationary

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    svg = render(block(), [(n, stationary(n)) for n in (24, 48)])
    if args.check:
        if OUT.read_text(encoding="utf-8") != svg:
            raise SystemExit(f"Stale graphic: {OUT}")
    else:
        OUT.write_text(svg, encoding="utf-8")
    print(OUT)
