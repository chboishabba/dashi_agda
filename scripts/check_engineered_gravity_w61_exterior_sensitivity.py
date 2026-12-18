#!/usr/bin/env python3
"""Exact Lipschitz bound for the W60 nonlinear Robin correction."""
from fractions import Fraction as Q
import check_engineered_gravity_w60_exterior as ext
# Parameter coordinates a=q(L)/1e-9, b=m(L)/1e-4.
# Variation in the affine part of the contraction map, per unit infinity
# distance of (a,b). Weighted value and derivative and mass norms.
parameter=max(ext.L*Q('1e-9')/ext.Y,ext.mu*ext.L*Q('1e-9')/ext.Z,Q('1e-4')/ext.M)
kappa=max(ext.rows)
solution_lip=parameter/(1-kappa)
# q'(L)+(mu+1/L)q(L) = -1/L int exp(-mu s) H(s) ds.
correction_lip=ext.DH*solution_lip/(ext.L*(ext.mu+ext.k))
assert solution_lip<Q('1.001') and correction_lip<Q('7e-14')
print('solution Lipschitz bound',float(solution_lip),'Robin correction Lipschitz bound',float(correction_lip))
print('PASS: exact conditional exterior boundary map sensitivity')
