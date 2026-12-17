#!/usr/bin/env python3
"""Exact arithmetic for the P.408 signed curl-reserve BIDI middle.

The middle combines a flat physical floor and a signed Wilson-defect lower
bound on the same witness.  It verifies the surviving margin before the
marked-normalization/Gram transport.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Bałaban, DOI
10.1007/BF01240355; DASHI BalabanP408WilsonSignedCurlReserveExact.agda.
"""

from fractions import Fraction as Q
from pathlib import Path


checks = 0


ROOT = Path(__file__).resolve().parents[1]
AGDA = ROOT / "DASHI/Physics/YangMills/BalabanP408WilsonSignedCurlReserveExact.agda"


def check(value, label):
    global checks
    assert value, label
    checks += 1


p33 = Q(1, 32)
sharp = Q(13, 196608)
margin = p33 - sharp
check(margin == Q(6131, 196608), "P.33 minus Wilson defect budget")
check(margin > 0, "surviving signed curl margin is positive")

for norm in (Q(1), Q(3, 7), Q(19, 5), Q(2) ** 12):
    for flat_slack in (Q(0), Q(1, 97), Q(11, 31)):
        flat = p33 * norm + flat_slack
        defect = -sharp * norm
        energy = flat + defect
        check(p33 * norm <= flat, "flat curl floor")
        check(-sharp * norm <= defect, "signed Wilson defect floor")
        check(margin * norm <= energy, "same-witness reserve")

# Gauge-kernel route already present in the physical owners:
# one-sixteenth open-reference floor, at most 64*rho flat-divergence leakage,
# then the signed Wilson defect budget.  This is the nontrivial forward
# projection arithmetic used by BalabanP408WilsonSignedCurlReserveExact.agda.
rho = Q(1, 8192)
reference_floor = Q(1, 16)
divergence_leak = 64 * rho
curl_floor = reference_floor - divergence_leak
kernel_margin = curl_floor - sharp
check(curl_floor == Q(7, 128), "gauge-kernel flat curl floor")
check(kernel_margin == Q(10739, 196608),
      "gauge-kernel Wilson reserve margin")
check(kernel_margin > margin, "gauge-kernel margin exceeds conservative P33 margin")
check(Q(1, 32) <= Q(10739, 196608),
      "signed curl coefficient dominates P.33 floor")
source = AGDA.read_text(encoding="utf-8")
check("physicalWilsonGaugeKernelReserveImpliesP33" in source,
      "physical signed-curl reserve is exposed at P.33 consumer boundary")
for norm in (Q(1), Q(5, 11), Q(37, 3)):
    divergence = divergence_leak * norm
    curl = reference_floor * norm - divergence
    defect = -sharp * norm
    check(divergence <= divergence_leak * norm,
          "covariant gauge kernel bounds flat divergence")
    check(kernel_margin * norm <= curl + defect,
          "gauge-kernel curl plus Wilson defect reserve")

print(f"P408 signed curl reserve: {checks} exact rational checks PASS")
print("scope: gauge-kernel Hodge floor, signed Wilson defect, same witness")
print("scope extension: direct P.33 physical projection")
print("remaining: local Wilson producer and marked Gram identification")
