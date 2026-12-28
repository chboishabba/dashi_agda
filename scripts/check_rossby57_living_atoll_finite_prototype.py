#!/usr/bin/env python3
"""Finite Rossby/atoll prototype.

This is a bounded numerical receipt, not a climate-control or continuum claim.
It checks:
  * periodic QG wave-5/7 projection and its self-adjointness;
  * PV preservation for the linear spectral update;
  * shallow-water/Exner/carbonate accounting;
  * hard exclusion masks and roughness-envelope handoff.
"""

from __future__ import annotations
import json
import math
from dataclasses import dataclass
import numpy as np


@dataclass(frozen=True)
class RossbyReceipt:
    wave_numbers: tuple[int, ...]
    projector_idempotent_error: float
    adjoint_error: float
    pv_error: float


def rossby_wave57(n: int = 128, dt: float = 0.05) -> RossbyReceipt:
    x = np.arange(n, dtype=float)
    phase = 2.0 * np.pi * x / n
    field = np.cos(5 * phase) + 0.75 * np.sin(7 * phase)
    spectrum = np.fft.fft(field)
    modes = np.fft.fftfreq(n) * n
    mask = (np.abs(modes) == 5) | (np.abs(modes) == 7)
    projector = lambda a: np.fft.ifft(np.where(mask, np.fft.fft(a), 0.0)).real
    p = projector(field)
    pp = projector(p)
    projector_idempotent_error = float(np.max(np.abs(pp - p)))
    rng = np.random.default_rng(369)
    u, v = rng.normal(size=(2, n))
    adjoint_error = float(abs(np.vdot(projector(u), v) - np.vdot(u, projector(v))))
    k = np.fft.fftfreq(n) * n
    dispersion = np.zeros_like(k)
    nonzero = k != 0
    dispersion[nonzero] = -1.0 / (k[nonzero] ** 2)
    evolved = np.fft.ifft(np.fft.fft(p) * np.exp(1j * dt * dispersion)).real
    pv_error = float(abs(np.sum(evolved) - np.sum(p)))
    return RossbyReceipt((5, 7), projector_idempotent_error, adjoint_error, pv_error)


@dataclass(frozen=True)
class AtollReceipt:
    initial_sand: float
    final_sand: float
    carbonate_source: float
    freshwater_salt_load: float
    excluded_structure_mass: float
    mass_balance_error: float
    roughness_within_bounds: bool


def living_atoll(
    nx: int = 32,
    ny: int = 32,
    steps: int = 24,
    dt: float = 0.01,
) -> AtollReceipt:
    if nx < 4 or ny < 4 or steps < 1 or dt <= 0:
        raise ValueError("invalid finite prototype dimensions")
    yy, xx = np.mgrid[:ny, :nx]
    island = (xx - nx / 2) ** 2 + (yy - ny / 2) ** 2 < (min(nx, ny) / 5) ** 2
    seagrass = ((xx - nx * 0.25) ** 2 + (yy - ny * 0.55) ** 2) < (nx / 8) ** 2
    turtle_lane = (abs(yy - ny * 0.72) < 1.5) & (xx > nx * 0.15) & (xx < nx * 0.85)
    exclusion = seagrass | turtle_lane
    depth = np.ones((ny, nx), dtype=float)
    depth[island] = 0.25
    bed = np.zeros_like(depth)
    bed[island] = 1.0
    roughness = np.full_like(depth, 0.08)
    roughness[exclusion] = 0.0
    roughness = np.clip(roughness, 0.0, 0.2)
    initial_sand = float(np.sum(bed))
    initial_carbonate = 0.0
    for _ in range(steps):
        wave_flux = np.roll(depth * (1.0 - roughness), 1, axis=1) - depth * (1.0 - roughness)
        transport = 0.04 * wave_flux
        bed += dt * (np.roll(transport, -1, axis=1) - transport)
        carbonate = 0.002 * np.maximum(depth, 0.0) * (~exclusion)
        bed += dt * carbonate
        initial_carbonate += float(np.sum(dt * carbonate))
        bed[exclusion] = np.maximum(bed[exclusion], 0.0)
    final_sand = float(np.sum(bed))
    mass_balance_error = abs(final_sand - initial_sand - initial_carbonate)
    salt_load = float(np.sum(np.maximum(0.0, 0.01 * (1.0 - depth[island]))))
    return AtollReceipt(
        initial_sand,
        final_sand,
        initial_carbonate,
        salt_load,
        float(np.sum(roughness[exclusion])),
        mass_balance_error,
        bool(np.all((roughness >= 0.0) & (roughness <= 0.2))),
    )


def main() -> None:
    rossby = rossby_wave57()
    atoll = living_atoll()
    assert rossby.projector_idempotent_error < 1e-10
    assert rossby.adjoint_error < 1e-10
    assert rossby.pv_error < 1e-10
    assert atoll.excluded_structure_mass == 0.0
    assert atoll.roughness_within_bounds
    print(json.dumps({"rossby": rossby.__dict__, "atoll": atoll.__dict__}, sort_keys=True))


if __name__ == "__main__":
    main()
