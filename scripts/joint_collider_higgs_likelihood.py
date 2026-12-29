#!/usr/bin/env python3
"""Fail-closed joint Higgs/collider likelihood runner.

The input is an explicit JSON payload containing source hashes, train/holdout
blocks, observed vectors, SM vectors and covariance matrices. Theory parameters
are not fitted: D must be supplied by the frozen carrier contract. The script
emits a diagnostic receipt and never promotes a result by itself.
"""
from __future__ import annotations
import argparse, hashlib, json, math
from pathlib import Path
from typing import Any

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def inverse(a: list[list[float]]) -> list[list[float]]:
    n = len(a)
    if n == 0 or any(len(row) != n for row in a):
        raise ValueError("covariance must be a non-empty square matrix")
    aug = [[float(x) for x in row] + [1.0 if i == j else 0.0 for j in range(n)]
           for i, row in enumerate(a)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[pivot][col]) <= 1e-14:
            raise ValueError("covariance is singular or not positive-definite")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        scale = aug[col][col]
        aug[col] = [x / scale for x in aug[col]]
        for r in range(n):
            if r != col:
                scale = aug[r][col]
                aug[r] = [x - scale * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]

def quadratic(residual: list[float], covariance: list[list[float]]) -> float:
    inv = inverse(covariance)
    return sum(residual[i] * inv[i][j] * residual[j]
               for i in range(len(residual)) for j in range(len(residual)))

def block_chi2(block: dict[str, Any], scale: float) -> tuple[float, int]:
    observed = [float(x) for x in block["observed"]]
    sm = [float(x) for x in block["sm"]]
    cov = block["covariance"]
    if len(observed) != len(sm) or len(cov) != len(observed):
        raise ValueError(f"{block.get('name', 'block')}: vector/covariance size mismatch")
    prediction = [scale * x for x in sm]
    return quadratic([o - p for o, p in zip(observed, prediction)], cov), len(observed)

def verify_sources(payload: dict[str, Any], base: Path) -> tuple[bool, list[dict[str, Any]]]:
    checks = []
    ok = True
    for source in payload.get("sources", []):
        path = base / source["path"]
        exists = path.is_file()
        actual = sha256_file(path) if exists else None
        passed = exists and actual == source.get("sha256") and bool(source.get("authority", False))
        checks.append({"path": source["path"], "exists": exists,
                       "expected_sha256": source.get("sha256"),
                       "actual_sha256": actual, "authority": bool(source.get("authority", False)),
                       "passed": passed})
        ok = ok and passed
    return ok, checks

def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("payload", type=Path)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    payload = json.loads(args.payload.read_text())
    D = float(payload["carrier"]["D"])
    if not (0.0 < D <= 1.0):
        raise ValueError("carrier.D must lie in (0,1]")
    kappa = D ** (1.0 / 3.0)
    signal_scale = kappa * kappa
    source_ok, source_checks = verify_sources(payload, args.payload.parent)
    train = [b for b in payload.get("blocks", []) if b.get("partition", "train") == "train"]
    holdout = [b for b in payload.get("blocks", []) if b.get("partition") == "holdout"]
    train_rows = [(b.get("name", "unnamed"), *block_chi2(b, signal_scale)) for b in train]
    holdout_rows = [(b.get("name", "unnamed"), *block_chi2(b, signal_scale)) for b in holdout]
    mass = payload.get("mass")
    mass_chi2 = None
    if mass:
        residual = float(mass["m0"]) * kappa - float(mass["observed"])
        mass_chi2 = (residual / float(mass["sigma"])) ** 2
    holdout_untouched = bool(payload.get("holdout_untouched", False))
    authority = source_ok and bool(payload.get("authority_token", False))
    result = {
        "schema": "Atom369HopfJointColliderHiggsLikelihoodReceipt",
        "carrier": {"D": D, "D_one_third": kappa, "signal_strength_scale": signal_scale,
                    "theory_parameters_fitted": 0},
        "mass": {"chi2": mass_chi2, "prediction_GeV": float(mass["m0"]) * kappa if mass else None},
        "train": [{"name": n, "chi2": c, "n": nobs} for n, c, nobs in train_rows],
        "holdout": [{"name": n, "chi2": c, "n": nobs} for n, c, nobs in holdout_rows],
        "source_checks": source_checks,
        "authority_token": authority,
        "holdout_untouched": holdout_untouched,
        "delta_dof": 0,
        "promotion": bool(authority and holdout_untouched and holdout and source_ok),
        "promotion_note": "Diagnostic only unless authoritative hashes and untouched holdout are both true."
    }
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
