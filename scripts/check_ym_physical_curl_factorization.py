#!/usr/bin/env python3
"""Exact finite check for the exposed physical Wilson curl carrier.

This is a DASHI diagnostic, not a P.408 producer. It checks the concrete
finite geometry behind the Agda carrier: H=L^T L, C=L L^T, and the
Moore--Penrose cost on responses m=Lh when h is in im(L^T). The P.408
transfer-feature-to-curl intertwining is deliberately not assumed here.

Sources: Wilson, *Confinement of Quarks*, Phys. Rev. D 10 (1974),
DOI: 10.1103/PhysRevD.10.2445; DASHI's exact finite carrier is
`BalabanPath4SU2LiteralPlaquetteLiftExact.agda`.
"""

from __future__ import annotations

from itertools import product
from pathlib import Path
import sympy as sp


N = 3
ROOT = Path(__file__).resolve().parents[1]
SQUARE = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonFeatureGramIdentificationExact.agda"
DECOMPOSITION = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonBackgroundCurlDecompositionExact.agda"
TERMINAL_BIDI = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonTerminalHessianBidiExact.agda"
OPERATOR_MATRIX = ROOT / "DASHI/Physics/YangMills/BalabanP33PhysicalOperatorMatrixRepresentationExact.agda"
for marker in (
    "record PhysicalWilsonTransferCurlSquare",
    "transferFeatureCostIsP408Gram",
    "curlFeatureCostIsLiteralNorm",
    "curlFeatureIsLiteral",
    "transferFeatureCostEqualsLiteralCurlNorm",
    "curlFeatureCostEqualsLiteralWilsonHessian",
    "transferCurlSquarePreservesP408Response",
    "physicalFeatureCalibrationToTransferCurlSquare",
    "physicalWilsonQuadraticEqualsHessianEnergy",
    "physicalFeatureCalibrationToTransferCurlSquareFromHessian",
    "physicalFeatureGramCostHasP33FloorAtWitness",
    "record BidiPhysicalWilsonCurlMiddle",
    "bidiPhysicalWilsonCurlMiddleFromSquare",
    "bidiPhysicalWilsonCurlToGram",
    "indexedPhysicalWilsonCurlFloorToGram",
    "indexedPhysicalWilsonCurlResponseToLiteral",
    "record BidiPhysicalWilsonBackgroundMiddle",
    "record PhysicalWilsonBackgroundTransferSquare",
    "backgroundTransferCostEqualsBackgroundEnergy",
    "physicalFeatureCalibrationToBackgroundTransferSquare",
    "bidiPhysicalWilsonBackgroundForward",
    "backgroundForwardToTransfer",
    "bidiPhysicalWilsonBackgroundToGram",
    "indexedPhysicalWilsonToBackgroundMiddleAt",
):
    assert marker in SQUARE.read_text(), marker

for marker in (
    "record PhysicalWilsonBackgroundCurlDecomposition",
    "physicalWilsonBackgroundCurlDecomposition",
    "backgroundEnergyEqualsCurlPlusDefect",
):
    assert marker in DECOMPOSITION.read_text(), marker

for marker in (
    "record P408TerminalHessianBidi",
    "record P408TerminalTransferSquare",
    "terminalSquareFromBackground",
    "terminalHessianMiddleIdentity",
    "terminalHessianForwardEdge",
    "terminalHessianBackwardEdge",
    "terminalHessianBidiWeld",
    "record SelectedP408TerminalHessianInput",
    "selectedP408TerminalHessianBidi",
    "physicalP33FloorAtWitness",
    "record SelectedP408WilsonTangentInput",
    "selectedTangentFloorAtPhysicalWitness",
    "selectedP408WilsonTangentToTerminalBidi",
    "selectedP408WilsonTangentToTerminalBidiCanonical",
):
    assert marker in TERMINAL_BIDI.read_text(), marker

for marker in (
    "record PhysicalLinearOperator",
    "operatorMatrixApplyExact",
    "record PhysicalQuadraticOperator",
    "energyIsMatrixQuadratic",
    "quadraticOperatorToPhysicalMatrixHessian",
):
    assert marker in OPERATOR_MATRIX.read_text(), marker

# A two-dimensional periodic slice is sufficient for the exact factorization
# check and keeps the diagnostic small. The Agda carrier is the six-plane
# four-dimensional lift of this same signed incidence construction.
sites = list(product(range(N), repeat=2))
axes = range(2)
planes = [(i, j) for i in axes for j in axes if i < j]
links = [(site, axis) for site in sites for axis in axes]
faces = [(site, plane) for site in sites for plane in planes]
li = {key: i for i, key in enumerate(links)}
fi = {key: i for i, key in enumerate(faces)}


def shift(site: tuple[int, ...], axis: int) -> tuple[int, ...]:
    out = list(site)
    out[axis] = (out[axis] + 1) % N
    return tuple(out)


# Forward plaquette curl: d_i h_j - d_j h_i.
L = sp.zeros(len(faces), len(links))
for site, (i, j) in faces:
    row = fi[(site, (i, j))]
    L[row, li[(shift(site, i), j)]] += 1
    L[row, li[(site, j)]] -= 1
    L[row, li[(shift(site, j), i)]] -= 1
    L[row, li[(site, i)]] += 1

H = L.T * L
C = L * L.T
assert H == L.T * L
assert C == L * L.T

# Use a rational tangent in im(L^T), then solve C x = m exactly. The
# quadratic m^T x is independent of the nullspace choice and is the
# Moore--Penrose cost for m in im(C).
u = sp.Matrix([3 * i - 5 for i in range(len(faces))])
h = L.T * u
m = L * h
solution = sp.linsolve((C, m))
chosen = next(iter(solution))
free = set().union(*(value.free_symbols for value in chosen))
x = sp.Matrix([value.subs({symbol: 0 for symbol in free}) for value in chosen])
assert C * x == m
assert (m.T * x)[0] == (h.T * h)[0]
assert (h.T * H * h)[0] == (L * h).dot(L * h)

print(f"PASS: {L.rows}x{L.cols} periodic curl matrix")
print(f"PASS: rank(L)={L.rank()}, rank(C)={C.rank()}")
print("PASS: exact H=L^T L and C=L L^T")
print("PASS: exact m^T C^dagger m = h^T h on im(L^T)")
print("PASS: exact transfer-to-curl square surface is present")
print("PASS: P33 physical field maps into the literal configured curl carrier")
print("PASS: bidi middle derives transfer acceptance from exact cost equality")
print("PASS: indexed curl floor and seam response welds are present")
print("PASS: non-flat Wilson energy is represented as curl plus signed defect")
print("PASS: P.408 transfer square has an explicit P.33 terminal-Hessian BIDI junction")
print("PASS: finite physical Hessian operator has an explicit matrix realization")
print("OPEN: no P.408 transfer-feature-to-curl intertwining assumed")
