# Portfolio pass 54 — orthogonal retained response and reversible coverage closure

12 December 2026. Research direction Johl Brown/DASHI, ChatGPT-assisted. Classical conditional expectation as orthogonal projection, Cauchy–Schwarz, finite constraint propagation and exact cover retain their standard attribution. This extends, but does not replace, the actual specialist owners: [YM BA98](https://github.com/chboishabba/dashi_agda/blob/2f38ea2ac07f37594cd5f323725d9ec2fc223974/Docs/physics/YMClayTerminalPeriodicThermalMarkWeld20261207.md) and [original dense-bank forward code](https://github.com/chboishabba/dashi_agda/blob/69fa01b650cb1928e00e41e221c5520308a61fdc/scripts/check_pnp_canonical_dense_search_20261210.js).

## 1. Exact allocation of the topology likelihood budget

On the literal shared-half short law mu, let nu=rho mu, E_mu rho=1, x=rho-1 in L2, and F a bounded original plaquette score (or any square-integrable shared-half insertion). Use exactly the deterministic retained inventory H of BA98. Let P=E_mu[.|H], y=F-E_mu F, x_H=Px, y_H=Py. Orthogonal projection gives

    E_nu F-E_mu F = <x_H,y_H> + <(I-P)x,(I-P)y>.
    chi=||x||²=chi_H+chi_perp, chi_H=||x_H||².
    Var(F)=Var(PF)+E Var(F|H).

Cross terms vanish exactly. The retained response is the signed pairing of the actual marginal likelihood r_H-1 and the common conditional score. The conditional remainder is bounded by sqrt(chi_perp E Var(F|H)), not sqrt(chi Var(F)). This alone does not pay the volume.

The actual BA98 endpoint B makes rho B-measurable. Let Q=E_mu[.|H,B], u=QF-PF. Then <(I-P)x,(I-P)y>=<(I-P)x,u>, since Qx=x and QP=P. In particular the original BA98 estimate E|u|<=epsilon_F and |u|<=2||F||_infty sharpen steel.3 to

    |error| <= sqrt(2||F||_infty epsilon_F (chi-chi_H)).          (54.1)

For the long-law conditional mean, r_H=E_mu[rho|H] and E_nu[F|H]-PF=E_mu[(rho-r_H)u|H]/r_H, on r_H>0 (zero marginal weight otherwise). Integrated in nu, the denominator cancels; conditional absolute value, global Cauchy–Schwarz give the SAME improved bound. This preserves the earlier volume payment on the admitted J,R,beta calendar without charging retained likelihood twice.

For the six actual original orientations, use F=sum Y_alpha, the common H, u=sum u_alpha. Apply Minkowski or E|u|<=sum epsilon_alpha and ||F||_infty<=sum ||Y_alpha||_infty, or bound each component separately with the common chi_perp. The retained term is exactly 2VT <x_H,PF-EF>; no sign from nonnegativity or projection. Its own Cauchy bound is 2VT sqrt(chi_H Var(PF)); total energy allocation is exact but a mesh-uniform signed relative estimate remains unpaid. One cannot infer chi_H small from localization of u. No new mandatory receiver, no differentiation through H, no physical-depth extrapolation or extra terminal. Original Wilson and BA72–73 hypotheses and same-H P.408 attachment remain as in BA98.

## 2. Conditional coverage closure on the existing original bank

The original forward probe tests every future owner for some alternative disjoint from the already paid bank, relaxing the last-owner coverage requirement. Keep the root guard and original ordinal ABI. Given a prefix with paid row set B and full original row inventory U, let M=U\\B and D_i the remaining lists of original admissible masks disjoint from B. Each original completion chooses one alternative per owner, disjoint masks with union M.

For a candidate a in D_i, form C_j(a)={b in D_j : a intersect b is empty}, for each j!=i. Reject a if any C_j(a) empty OR if

    a union (union over j!=i, b in C_j(a) of b) != M.            (54.2)

All masks are subsets of M. The first test is future pair support; the second pays a necessary original row-coverage obligation. Apply simultaneously to every current list until fixed point or empty owner. Every actual completing tuple survives each round: its own alternatives witness all C_j and cover M. Induct on rounds. Empty domain certifies no completion of this prefix; nonempty fixed point does NOT certify inhabitation. Three owners each with alternatives {row0},{row1} have all pair supports and row-union coverage but cannot pay both rows exactly once; closure leaves every candidate. Hence no C1 or universal clock claim.

For N total alternatives and R rows, a naive all-pairs sweep costs O((N²+N) ceil(R/w)) word operations using w-bit masks, plus scans of owner labels and temporary storage. At most N strict deletion rounds plus one final sweep; O((N+1)(N²+N) ceil(R/w)) conditional word work on acquired explicit masks, not a literal tape clock. Reversible integration must retain original list identities, record deleted ordinals, restore in reverse at rollback, and charge every sweep, row scan and restoration. This candidate is not yet integrated into the existing literal finite table. Keep its original forward probe and occurrence publication authority; avoid a compulsory new receiver. C1 remains uniform affordable productive selection; C2 partialPaid whole-run and literal clock; H1/H2/S1 unchanged.

## 3. Evidence

The independent finite JavaScript comparator [script](../../scripts/check_portfolio54_retained_coverage.js) executed in the connector JavaScript runtime (not native workstation, no CI). Exact BigInt projection checks and exhaustive completion comparison on small explicit masks: {"thermal":3584,"strict":512,"cover":800,"tuples":547,"positive":148,"removed":1706,"extra":251,"refused":652,"negative_controls":2}. Counts refer to synthetic controls only; no original source acquisition speed claim. The last-owner coverage test is strictly necessary on the relaxed original bank; nonempty domains do not imply exact feasibility. No Agda/Lean kernel replay or continuous Wilson integration. Both Clay flags remain false.
