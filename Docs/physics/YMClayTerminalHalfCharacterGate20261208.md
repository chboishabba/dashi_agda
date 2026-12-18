# P.91 — exact reflected half-character elimination on the actual P.71 gate

8 December 2026. Johl Brown / DASHI source-specific synthesis, ChatGPT-assisted. Preserve Wilson, Bałaban, replica switching/disagreement percolation, finite-field linear duality and conditional Cauchy–Schwarz as prior mathematics; distinct JMD, meta-introspector and October donor attribution. Entry #1557 a917f36efa24df4171d82e2a66ef46980c88be4d; #1536 a6c7d9b1, #1444 ae7fc107, #1585 edf93054. Reopened P.313–317, P.274–279, P.342–346, P.88 and newly committed P.391–395, plus selected actor roadmap. Targeted not exhaustive audit. This is a finite source-specific reduction of the existing P.71 obstruction, NOT a new mass criterion or a proof of weak-coupling physical decay.

## Exact elimination on the two actual halves

Keep the original independent full Wilson replicas, paired two-plane boundary A2, original factor splitting and affine active-row law from P.313/315. The centered complete calibrated mark U is supported in S strictly inside the positive half. Exterior E is a subset of the shared boundary A disjoint from S. Condition on the full paired boundary (both oriented configurations, not just their unordered pairs). The two halves including their auxiliary activation labels are then independent. Use the nontrivial pair coordinates only, removing coincident coordinates. Write B=A minus E, positive free interior F+, negative free interior F- (including all reflected source coordinates, which are NOT constrained). For the exact switch test set y_E=0, y_S=t 1, t=1. Shared free boundary vector is b. At fixed active half matrices M+, M-, the equations are homogeneous in the switch, regardless of the signs of the original affine right hand sides.

Define the subspace L+ of boundary-character/parity pairs (v,e) by taking every row combination of M+ that vanishes on F+, restricting to B and replacing its S columns by the sum of their coefficients mod 2. Define L- by taking every row combination of M- vanishing on F-, restricting to B. Discard E columns only because their switch is fixed zero. These are exact left-nullspace eliminations on the original active rows; do not drop signed action terms or count bare crossing rows instead. Ordinary linear solvability gives:
  positive feasible iff v dot b + e t=0 for every (v,e) in L+;
  negative feasible iff v dot b=0 for every v in L-.
Indeed a right hand side belongs to the image of the free-column matrix iff every left annihilator kills it. Thus the full P.313 event R at t=1 is exactly
  R = { (0,1) in L+ + (L- x {0}) }
    = { O+ intersects L- },
  O+ = {v : (v,1) in L+}.
For the first equality use the same linear solvability test on the shared b: an odd-parity zero-boundary row is precisely inconsistency. For the second equality combine one row from each subspace, noting that both are closed under sums. O+ is empty or an affine coset of the even subspace H+={v:(v,0) in L+}. In particular if O+ is empty the entire negative half is immaterial; if 0 is in O+ the obstruction is intrinsic to the positive half. Otherwise the unpaid event is the intersection of a specific odd coset with a negative half boundary row space. Exact even-row geometry can repair a fixed-switch crossing by extending the switch through free interior and shared boundary coordinates.

This avoids treating all boundary crossings as physical connections. For example take a positive row s+b and negative row b+v with s in S, b in B, v in F-. The switch supported on S alone crosses the positive row, but y_s=y_b=y_v=1 solves both; the odd coset is {b}, the negative eliminated dual is {0}. Fixing b to the exterior changes this to a genuine obstruction. This is a finite active-row fixture, not a claim of positive probability or size of this event on a physical Wilson trajectory.

## Actual source-weighted reflected boundary response

At fixed A2 let h index the positive half signature O+ (or a finer signature if desired), with probabilities p_h. Write f_h=E[Delta U | A2,h], setting zero when p_h=0. Let
  r_h=P_-(L- intersects h | A2).
Conditional half independence, including the exact auxiliary labels, gives the exact gated boundary mean
  J_*=E[Delta U 1_R | A2]=sum_h p_h f_h r_h.
No conditional independence of boundary coordinates, of the marks, or of rows inside an original action factor is assumed. The same P.313 erasure identity now gives for every centered unit L2 exterior test G,
  2 E[U conj(G)] = E[J_* conj(Delta G)],
  ||Q_E m||^2 <= E|J_*|^2/2, m=Q_A U.
The denominator ||m||^2 is still the actual reflected norm, and E|E[Delta U|A2]|^2=2||m||^2. At each boundary,
  |J_*|^2 <= (sum_h p_h r_h)(sum_h p_h r_h |f_h|^2).
This follows by weighted CS, not by replacing a signed source mean by its variance or by assuming a small unweighted activation event. The right hand side can also be bounded by E[|Delta U|^2 1_R|A2] using conditional Jensen. Unlike P.315's fixed-switch union, R is exact; the raw weighted indicator bound cannot increase on using R instead of that union. There is NO general pointwise comparison of the two signed gated means because deleting terms may remove cancellations. In particular a small r_h without control of the source-conditioned amplitudes is insufficient for the OS-relative estimate. Likewise the conditional bound is not an estimate of the retained covariance without the actual boundary law.

Finite implementation: eliminate free columns by GF(2) pivoting (or reference row-span enumeration for small cases), then test odd-coset intersection by a shared-boundary linear solve. Conditional distributions of these signatures must be calculated with the actual activated action-factor law and oriented boundary; a row-space state can be propagated by adding each factor's allowed row set with its true joint probabilities before eliminating finished columns. No polynomial bound on the number of states is claimed. The negative-half support has its own unrestricted columns, not a second forced flip of the reflected source. This is the existing P.71 gate evaluated exactly across halves, not independent-swap or new gauge inverse.

## Verification and controlling P0

Local reference scripts/check_ym_half_character_gate.py: 13554 exact integer/rational assertions PASS, local Git blob 191736e299b866e434c203ee19898022efe5cb8a. Exhaustive small even-row half matrices up to three rows on each half, literal switch enumeration, odd-coset structure, rational conditional signature contraction. 730 fixed-switch false obstructions repaired in the enumerated fixtures (not an empirical Wilson rate). No continuous Wilson integration, original selected-limit numerical check or Agda kernel acceptance. No CI.

B primary remains P.54/77/45 common strict physical decrement on the complete selected dense words; P.274–279 exact separated retained covariance already exists. The P.71 alternative now has a concrete exact obstruction to charge: the weighted odd-boundary-character intersection of the two actual halves, including intrinsic source obstructions and neutral/coherent/winding rows. Next actual estimate must bound the signed source-weighted J_* relative to the noncollapsed physical reflected Gram, with physical spacing and selected limits, or pay the direct dense-word decrement instead. A cardinality rank or small raw unweighted event is insufficient; no new gate criterion demanded on the direct route. P.76 large all-rough elimination does not bound the remaining mixed and regular-mediated character intersections.

UV: P.391–395 already pay prior marked transport, summable direct representation rank drift, low-rank linear receiver and all-group Casimir correction. P.88 outer adjoint directed integral, common nonlinear remainder and normalized coupling enclosure remain open; preserve finite-node ordered terms. No claim the exact finite gate or the UV correction solves B. A/C selected reviewed witness scope and native same-source/group/clock attachment, independent analytical and formal acceptance remain separate. Both Clay flags false. Clay official status still unsolved (https://www.claymath.org/millennium/yang-mills-the-maths-gap/, checked 8 December 2026).
