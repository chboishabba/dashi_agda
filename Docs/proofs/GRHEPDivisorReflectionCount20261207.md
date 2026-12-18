# Actual divisor, reflected completed actor, growth and closed-height admission

DASHI integration. Classical Hadamard/Gamma and argument principle attribution;
PNT+ Matteo Cipollina and contributors, zeta23 Alpöge–Furman/Anthropic and Mathlib
(Apache-2.0); BMOR (Bennett, Martin, O'Bryant, Rechnitzer), EP (Ernvall-Hytönen,
Palojärvi). Source-written Lean candidates, not kernel receipts.

## Exact source transport

PNT+ pin 471f10c8164d59ed782680c5cd5d884e632e43c9, DivisorIndex.lean
defines Sigma z : C, Fin(toNat(divisor(z))) restricted to z != 0.
Zeta23 ThmE/Statement.lean (1aaec6accad36bad8fb204a4b974a58524d3bc98)
defines LZeros with carrier IsNontrivialZeroL and mult zeroMultL definitionally.
GRHEPDivisorFiberExact.lean constructs explicit forward and inverse dependent
maps by Fin.cast along completed_divisor_mult, slotEquiv, summable regrouping
via Equiv and Sigma tsum, and the actual paired identity. No arbitrary
enumeration or rearrangement of nonsummable bare reciprocals.

## Functional equation suffices for reflected mass

Use actual completedLSym_one_sub from CountByIntegralChi.lean
(924cc5c863b9429d18c53faf2ddb99bf66010592). Its derivative divided by
the original functional equation gives D_chi(1-z)=-D_inv(z); the root
number is nonzero and cancels. With w=2+ih, v=-1+ih, z=2-ih, both w,v
are nonzeros of completedLSym by the actual zero support. On GRH the
paired kernel is 3/(9/4+(gamma-h)^2). Hence
M_chi(h) = D_chi(w)+D_inv(z), a real nonnegative sum. No need to first
prove the conjugation theorem to obtain upper bounds. Bound the real
parts of these two actual derivatives by the original same-conductor
Gamma and Dirichlet-series estimates; the previous near/outer/Laurent
comparisons remain valid. For Laurent, |F_chi(2)|<.570, and both
completed derivatives have real part <=.570+.5 log(q/pi)+.5
(using digamma <=1 at the parity coordinates), so |b_a|<2 log q+4.850+a
as before. The identity M=2 Re D_chi(w) remains true with conjugation,
but is not a required formal seam for this upper bound.
GRHEPActualReflectionExact.lean uses actual logDeriv_comp and
logDeriv_const_mul; pointwise denominator product explicit. Real-tsum
projection and analytic caps still require formal acceptance.

## Actual order-one growth

GRHEPCompletedGrowthExact.lean supplies Euler integral norm domination
by Real.Gamma(Re z), direct L_right_half from LGrowth, epsilon-family
conversion from r log r to the exact upstream EntireOfOrderAtMost 1,
and functional-equation reflection of the two half-plane bounds.
For a=Re((s+parity)/2)>=1/4, take n=ceil(a). Pointwise for t>0,
t^(a-1)<=t^(-3/4)+t^n: for t<=1 use the first term, for t>=1
use the second. Multiply by exp(-t), integrate and use Euler:
Gamma(a)<=Gamma(1/4)+n!. With n<=1+a and n!<=(n+1)^n this gives
log growth <= O((1+|s|)log(2+|s|)). The q and pi powers and the
existing polynomial L-bound are absorbed in the same conductor-dependent
constant. This ordinary remaining half-plane estimate is not yet a
complete Lean body; source-level order theorem still takes the two
half-plane log-growth bounds. Do not mark the order hypothesis admitted.

## Closed BMOR carrier and exact remaining count

BMOR Math Comp 90 (2021), DOI 10.1090/mcom/3599, Cor 1.2 printed p1456
has log(qT) in both error branches. Theorem 1.1 and Section 6 use
general contour/Jensen/Backlund estimates plus the certified low-height
dataset (806544 zeros, 80818 primitive characters, q<935, ell<=6).
Do not replace it with zeta23 rvmChi asymptotic or localCountChi.
Existing rvmChi and rectangleIntegral'_logDeriv_completedLSym_eq_NcountL
are structural donors, not numerical BMOR admission. Exact remaining
general bound, numerical interval certificates and finite dataset
coverage remain explicit.

GRHEPClosedCountTransportExact.lean gives a right gap by the minimum
of T+1 and the actual finitely many absolute ordinates in (T,T+1].
For T<u<U there are no boundary zeros and the closed count at u equals
the closed count at T, which also equals the existing half-open N(-u,u).
The sequence T+(U-T)/(n+2) approaches T from the right, so every continuous
two-sided regular-height bound transfers to the exact closed count.
This includes the case of a zero exactly at -T, +T, or both, with all
multiplicities. Continuity is required only at admissible positive
heights, not globally at zero. Preserve the already corrected BMOR
offset in GRHEPBoundedHeightExact.

## External principal-character cross-pollination (not BMOR)

HaveMindHive/schoenfeld-lean README blob c7041fb35687dd855a76e043fef727c19df7c750
and S1-zero-counting/BerryKeating_v1.0_11-27-2026.lean blob
f5a475e649cc3eb3b05b0b16c997bf3fc64a73b2 inspected. Rayn-McLean and
contributors, Apache-2.0. The actual berry_keating_count statement
has T>=14, zeta only, error 4.5 log T+17.1 and a one-sided count.
Potential principal count/argument-principle donor, not a uniform
Dirichlet count, not the original BMOR constants. Existing
GRHDirectSchoenfeld.lean already owns isolated principal estimate
handoff; do not duplicate it. Upstream README's kernel and RH claims
not independently accepted here. It reports Lean 4.37.0-rc1, distinct
from pinned PNT+ 4.36.0. No external code copied.

## Executed acceptance

Local timeout 90 Python/SymPy ran check_grh_divisor_closed_gap.py:
2 exact symbolic identities, 51030 exact finite rational controls PASS;
local Git blob 6dba99a041728a89d6a0042b29c524dba57cbe8e.
Also locally reran the preceding check_grh_reflected_zeta_budget.py:
3 symbolic identities, 3084 rational controls PASS; blob
2647d702e64d40d0e19da83b32120295be11a05e.
These are finite/arithmetic regressions, not proof of the infinite series,
functional equation or the global zero count. Lean/Lake/Agda unavailable
on PATH; no CI or merge. No unconditional RH/GRH or security claim.
