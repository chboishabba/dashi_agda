#!/usr/bin/env python3
"""Generate a standalone visual derivation of the offset-averaged packet error.

Johl Brown / DASHI, ChatGPT-assisted, TG159. This is a DASHI calculation on
TG156 PO2 and TG158 JP4 (chboishabba/dashi_agda @ 7a902b23, Docs/physics/
YMClayP408RelativePhaseOccupation20261214.md and YMClayP408JointPhasePinching20261214.md).
The two-level normalization is illustrative. No Wilson spectral data is assumed.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import exp, expm1, log, sinh
from pathlib import Path
from xml.etree import ElementTree as ET


ink, muted, sea, rust = "#132f46", "#385568", "#006962", "#9d360e"
bg, paper, ice, peach = "#f6f5ee", "#ffffff", "#dcf2ed", "#ffe3d2"


def canvas():
    svg = ET.Element("svg", xmlns="http://www.w3.org/2000/svg", width="1080",
                     height="1380", viewBox="0 0 1080 1380", role="img",
                     **{"aria-labelledby": "title description",
                        "font-family": "DejaVu Sans, sans-serif"})
    def box(x, y, w, h, fill, r=0):
        ET.SubElement(svg, "rect", x=str(x), y=str(y), width=str(w), height=str(h),
                      rx=str(r), fill=fill)

    def label(x, y, text, size=21, color=ink, bold=False, align="start"):
        attrs = {"font-size": str(size), "font-weight": "bold" if bold else "normal",
                 "text-anchor": align}
        ET.SubElement(svg, "text", x=str(x), y=str(y), fill=color, **attrs).text = text

    def heading(y, n, text):
        label(55, y, n, 24, sea, True)
        label(113, y, text, 26, ink, True)

    return svg, box, label, heading


def render():
    s, t = Fraction(4, 5), Fraction(3, 5)
    gap = log(s / t)
    width = 4 * gap
    p = Fraction(1, 4)
    uncut, split = (s - t)**2, s*s + t*t
    mean = (1 - p)*uncut + p*split
    assert split == 1 and mean == uncut + 2*s*t*p == Fraction(7, 25)

    svg, box, label, heading = canvas()
    ET.SubElement(svg, "title", id="title").text = "Why energy bins add error"
    ET.SubElement(svg, "desc", id="description").text = (
        "A uniform shift puts a boundary between two energies with probability "
        "equal to their separation divided by bin width, capped at one. For amplitudes "
        "0.8 and 0.6, a one-quarter chance of a split raises the mean squared cost "
        "from 0.04 to 0.28. At small energy gaps the added error is linear "
        "while the original cost is quadratic. A fixed threshold is a separate cut."
    )

    def decimal(x):
        return f"{float(x):.2f}"

    box(0, 0, 1080, 1380, bg)
    box(0, 0, 1080, 148, ink)
    label(55, 40, "DASHI  /  YANG–MILLS  /  TG159  /  PAIR CALCULATION", 17, ice, True)
    label(55, 93, "Why energy bins add error", 43, paper, True)
    label(55, 128, "Two nearly equal thermal weights can land on opposite sides of a boundary.", 21, paper)

    heading(197, "01", "Start with one pair of energy levels")
    label(55, 234, "A transformation mixes two levels. Compare their thermal amplitudes, the square")
    label(55, 263, "roots of their probabilities. Higher energy means a smaller amplitude.")
    box(55, 285, 970, 84, paper, 10)
    for x, name, value, color in [(78, "Lower", s, sea), (365, "Higher", t, rust)]:
        label(x, 320, f"{name}     {'s' if value == s else 't'} = {decimal(value)}", 20, color, True)
        box(x, 336, 240, 11, bg)
        box(x, 336, 240*float(value), 11, color)
    label(664, 318, "Squared difference", 19, muted)
    label(664, 350, f"(s − t)² = {decimal(uncut)}", 25, ink, True)

    heading(420, "02", "Slide the row of bins by one full width")
    label(55, 457, "Each boundary position is equally likely. Only positions between the levels split them.")
    left, span = 80, 920
    lower = left + 3*span//8
    upper = lower + int(span*gap/width)
    for x, name in [(lower, "Lower"), (upper, "Higher")]:
        label(x, 504, name, 18, ink, True, "middle")
    box(left, 519, span, 58, ice)
    box(lower, 519, upper - lower, 58, peach)
    for x in (lower, upper):
        box(x-2, 513, 4, 70, ink)
    for x, name, color in [(left+3*span//16, "Together", sea), (left+span//2, "Split", rust),
                           (left+13*span//16, "Together", sea)]:
        label(x, 556, name, 21, color, True, "middle")
    label(left, 606, "0", 18, muted)
    label(540, 606, "gap d = Δ / 4", 19, rust, True, "middle")
    label(1000, 606, "width Δ", 18, muted, False, "end")
    label(55, 646, "Split probability   p = min(1, d / Δ)", 24, ink, True)
    label(1024, 646, "Here   p = 1 / 4", 23, rust, True, "end")

    heading(701, "03", "Count the squared difference in each bin")
    for x, fill, color, title, formula in [
        (55, ice, sea, "Together    •    75%", f"(s − t)² = {decimal(uncut)}"),
        (549, peach, rust, "Split    •    25%", f"(s − 0)² + (0 − t)² = {decimal(split)}"),
    ]:
        box(x, 724, 476, 98, fill, 9)
        label(x+20, 758, title, 20, color, True)
        label(x+20, 799, formula, 24, ink, True)
    label(55, 861, "A split removes the cancellation between s and t. It adds 2st each time.")
    box(55, 885, 970, 73, ink, 9)
    label(77, 931, "Average   (s − t)² + 2st p", 25, paper, True)
    label(1002, 931, f"{decimal(uncut)} + {decimal(2*s*t*p)} = {decimal(mean)}", 25, ice, True, "end")

    heading(1009, "04", "Shrink the gap and keep the width fixed")
    label(55, 1047, "Use energy units where t / s = exp(−d). Set Δ = 4 log(4/3) and keep s² + t² = 1.")
    for x, title in [(77, "Gap d"), (384, "Original cost"), (708, "Added cost")]:
        label(x, 1093, title, 19, muted, True)
    for i, d in enumerate((0.01, 0.005)):
        ratio = exp(-d)
        original = expm1(-d)**2 / (1 + ratio**2)
        extra = 2*ratio*d / (width*(1 + ratio**2))
        y = 1131 + 38*i
        box(55, y-27, 970, 36, paper)
        for x, value in [(77, f"{d:.3f}"), (384, f"{original:.7f}"), (708, f"{extra:.7f}")]:
            label(x, y, value, 21, ink)
    label(55, 1218, "As d tends to zero, 1 − exp(−d) behaves like d. The costs scale as d² / 2 and d / Δ.", 21, ink, True)
    label(55, 1254, "So no fixed multiple of the original cost controls this sharp binning error.")
    box(0, 1280, 1080, 100, ink)
    label(55, 1311, "Scope   •   Both levels pass the energy threshold. If only one passes, its squared", 18, paper)
    label(55, 1338, "amplitude is the entire cost. Multiply each pair’s cost by its mixing strength |Vᵢⱼ|²", 18, paper)
    label(55, 1365, "and sum for the squared commutator. These example levels are illustrative.", 18, paper)
    ET.indent(svg)
    return ET.ElementTree(svg)


def adjacent():
    """Compare TG156 PO1's normalized squared sinh factor with two bin tests."""
    svg, box, label, heading = canvas()
    ET.SubElement(svg, "title", id="title").text = "Two independent shifts match the small-gap scale"
    ET.SubElement(svg, "desc", id="description").text = (
        "Keep a pair only if exactly one bin boundary separates it on each of two "
        "independently shifted grids. In bin units x the probability is x squared "
        "up to one, then (two minus x) squared up to two, then zero. The normalized "
        "squared hyperbolic sine lies below x squared on the first interval only. "
        "Pairs of equal energy never pass. Pairs beyond one bin can still pass."
    )

    def chance(x):
        return max(0, 1 - abs(1 - x))**2

    def contrast(x):
        return (sinh(x) / sinh(1))**2  # plotted example only, baν/2 = 1

    box(0, 0, 1080, 1380, bg)
    box(0, 0, 1080, 148, ink)
    label(55, 40, "DASHI  /  YANG–MILLS  /  TG159  /  ADJACENT ENERGY BINS", 17, ice, True)
    label(55, 93, "Two shifts filter out equal energies", 41, paper, True)
    label(55, 128, "Keep a pair only when its energy levels land in neighbouring bins on both grids.", 21, paper)

    heading(197, "01", "Count the boundaries between the levels")
    label(55, 235, "Write x = d / ν for energy gap d in units of bin width ν. Slide one grid uniformly.")
    label(55, 265, "Neighbouring bins mean exactly one boundary between the levels.")
    for x, start, end, desc, formula, fill, color in [
        (55, 0, 1, "Zero or one boundary", "P(one) = x", ice, sea),
        (550, 1, 2, "One or two boundaries", "P(one) = 2 − x", peach, rust),
    ]:
        box(x, 291, 475, 133, fill, 9)
        label(x+20, 326, f"{start} ≤ x ≤ {end}", 21, color, True)
        label(x+20, 364, desc)
        label(x+20, 403, formula, 24, color, True)
    label(55, 462, "The average count is x, so the two possible counts fix the odds. At x ≥ 2, none pass.")

    heading(518, "02", "Repeat with a fresh, independent shift")
    label(55, 557, "Multiply the two probabilities. Reusing the same shift would count the test only once.")
    label(55, 591, "For a half-bin gap, half the shifts pass each test and one quarter pass both.")

    left, bottom, step, height = 117, 937, 394, 255

    def coords(x, y):
        return f"{left+step*x:.2f},{bottom-height*y:.2f}"

    def curve(points, color, dashed=False):
        ET.SubElement(svg, "polyline", points=" ".join(points), stroke=color,
                      fill="none", **{"stroke-width": "5", "stroke-linejoin": "round",
                                      "stroke-dasharray": "9 7" if dashed else "none"})

    box(55, 616, 970, 395, paper, 10)
    box(left, bottom-height, step, height, ice)
    box(left+step, bottom-height, step, height, peach)
    for y in [0, 0.25, 0.5, 0.75, 1]:
        box(left, bottom-y*height, step*2.2, 1, "#afc3c4")
        label(left-10, bottom-y*height+6, f"{y:g}", 17, muted, False, "end")
    for x in [0, 0.5, 1, 1.5, 2]:
        label(left+step*x, bottom+25, f"{x:g}", 18, muted, False, "middle")
    label(left, 656, "Solid  •  Both tests pass", 19, sea, True)
    label(left+step, 656, "Dashed  •  Normalized contrast at baν/2 = 1", 18, rust, True)
    label(left+22, 710, "Target range", 19, ink, True)
    label(left+step+210, 710, "Extra pairs", 19, ink, True)
    label(left+22, 739, "x²", 25, ink, True)
    label(left+step+210, 739, "(2 − x)²", 25, ink, True)
    label(left+step, 993, "Gap in bin widths   x = d / ν", 18, muted, True, "middle")
    curve([coords(k/100, chance(k/100)) for k in range(221)], sea)
    curve([coords(k/100, contrast(k/100)) for k in range(101)], rust, True)
    assert all(contrast(k/100) <= chance(k/100) for k in range(101))
    assert [chance(k/2) for k in range(6)] == [0, 0.25, 1, 0.25, 0, 0]

    heading(1060, "03", "Compare with the physical energy contrast")
    label(55, 1099, "Let a be the duration of one time step and b the step count. Set z = baν / 2 > 0.")
    label(55, 1132, "The curve sinh starts at zero and bends upward, so it lies below its endpoint chord.")
    box(55, 1154, 970, 71, ink, 9)
    label(540, 1199, "For 0 ≤ x ≤ 1,     sinh(zx) ≤ x sinh(z)     gives     [sinh(zx) / sinh(z)]² ≤ x².",
          22, paper, True, "middle")
    label(55, 1260, f"At x = 0.5 and z = 1, the contrast is {contrast(0.5):.4f}. The filter gives 0.25.")
    box(0, 1280, 1080, 100, ink)
    label(55, 1311, "Scope   •   Equal energies contribute zero. Gaps between ν and 2ν still add weight", 18, paper)
    label(55, 1338, "to the bound. The comparison covers the squared sinh factor only. The physical", 18, paper)
    label(55, 1365, "transition weights and any unequal time padding must still be included.", 18, paper)
    ET.indent(svg)
    return ET.ElementTree(svg)


if __name__ == "__main__":
    parser = ArgumentParser(description="Draw the sharp energy-bin comparison.")
    parser.add_argument("output", type=Path, help="Destination SVG file")
    parser.add_argument("adjacent_output", type=Path, nargs="?", help="Optional second SVG for two grid shifts")
    args = parser.parse_args()
    render().write(args.output, encoding="utf-8", xml_declaration=True)
    if args.adjacent_output:
        adjacent().write(args.adjacent_output, encoding="utf-8", xml_declaration=True)
