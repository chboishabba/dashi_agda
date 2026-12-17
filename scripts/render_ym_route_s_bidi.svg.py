#!/usr/bin/env python3
"""Render the Route-S analytic BIDI proof boundary as a self-explaining SVG.

This is a documentation aid, not a proof certificate.  Every edge is labelled
with the object it consumes and the exact analytic obligation that is still
required.  It intentionally keeps finite receipts visually separate from the
three physical analytic gates.
"""

from pathlib import Path


OUT = Path(__file__).with_name("ym_route_s_bidi.svg")


def esc(value: str) -> str:
    return (value.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))


def box(x: int, y: int, w: int, h: int, title: str, lines: list[str], fill: str) -> str:
    body = [
        f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="14" fill="{fill}" stroke="#243447" stroke-width="2"/>',
        f'<text x="{x + 18}" y="{y + 30}" class="title">{esc(title)}</text>',
    ]
    for i, line in enumerate(lines):
        body.append(f'<text x="{x + 18}" y="{y + 58 + 22 * i}" class="body">{esc(line)}</text>')
    return "\n".join(body)


def arrow(x1: int, y1: int, x2: int, y2: int, label: str, color: str) -> str:
    midx = (x1 + x2) // 2
    return "\n".join(
        [
            f'<path d="M{x1},{y1} L{x2},{y2}" stroke="{color}" stroke-width="3" fill="none" marker-end="url(#{"arrow-red" if color == "#b23a48" else "arrow-blue"})"/>',
            f'<text x="{midx - 80}" y="{min(y1, y2) - 12}" class="edge">{esc(label)}</text>',
        ]
    )


svg = f'''<svg xmlns="http://www.w3.org/2000/svg" width="1400" height="820" viewBox="0 0 1400 820">
<defs>
  <marker id="arrow-blue" markerWidth="10" markerHeight="10" refX="8" refY="3" orient="auto"><path d="M0,0 L0,6 L9,3 z" fill="#1769aa"/></marker>
  <marker id="arrow-red" markerWidth="10" markerHeight="10" refX="8" refY="3" orient="auto"><path d="M0,0 L0,6 L9,3 z" fill="#b23a48"/></marker>
  <style>
    .title {{ font: 700 20px sans-serif; fill: #17202a; }}
    .body {{ font: 16px sans-serif; fill: #243447; }}
    .edge {{ font: 600 15px sans-serif; fill: #243447; }}
    .caption {{ font: 17px sans-serif; fill: #243447; }}
    .small {{ font: 14px sans-serif; fill: #4b5d6b; }}
  </style>
</defs>
<rect width="1400" height="820" fill="#f7fafc"/>
<text x="48" y="48" class="title">Route-S: one physical Wilson family must pass both terminal consumers</text>
<text x="48" y="78" class="caption">Read left-to-right: finite geometry is the carrier; the red gates are actual analytic theorems, not adapters.</text>

{box(55, 145, 300, 205, "Forward edge", [
    "Original Wilson family", "same marked M+ε normalization", "CMP116 localization", "same-family tails"], "#e7f1fb")}
{box(550, 125, 315, 250, "Shared BIDI middle", [
    "one indexed cutoff family", "same carrier and observables", "same normalization and marks", "carries both proof witnesses", "projects to Route-S P0"], "#fff4d6")}
{box(1045, 145, 300, 205, "Backward edge", [
    "same transfer family", "OS semigroup meaning", "Wilson matrix element", "cyclic overlap + completeness"], "#e7f1fb")}

{arrow(355, 245, 550, 245, "physical producer", "#b23a48")}
{arrow(865, 245, 1045, 245, "same-object receiver", "#b23a48")}

<text x="55" y="450" class="title">What is already paid</text>
{box(55, 475, 400, 185, "Paid carrier facts", [
    "finite Wilson insertion identities", "same-carrier rational/real rewrites", "real pinned-carrier expectation tails", "P.408/P.33 conditional welds"], "#e8f5e9")}
<text x="500" y="450" class="title">What is not paid by those receipts</text>
{box(500, 475, 845, 245, "Remaining physical source gates", [
    "1. Uniform CMP116/Wilson localization on the actual cutoff family", "2. Same-family thermodynamic/continuum tail for the literal Wilson presentation", "3. OS transfer-semigroup / matrix-element / overlap / physical-spectrum identification", "R278 supplies the limit compiler once this exact carrier is inhabited.", "Each remaining gate must still be a theorem on the shared object."], "#fde8e8")}

<text x="55" y="760" class="small">Source surface: scripts/check_ym_route_s_bidi_terminal_middle.py and Docs/roadmaps/YMClayP408CurrentCompletionCut20261215.md.  Red means open analytic evidence.</text>
</svg>
'''

OUT.write_text(svg, encoding="utf-8")
print(f"wrote {OUT}")
