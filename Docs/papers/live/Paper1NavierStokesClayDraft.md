# Paper 1 Draft: Periodic Navier–Stokes Signed-Commutator Reduction and Shared Analytic Frontier

## Correction-first source-body re-audit — 3 December 2026

Actual master [NSClayFacingBLiteralRowAnalyticMaxCut20261004Exact.agda](https://github.com/chboishabba/dashi_agda/blob/57e509d29202b85cbea10964911bd100fa818d81/DASHI/Physics/Closure/NSClayFacingBLiteralRowAnalyticMaxCut20261004Exact.agda) (8834636f) constructs literalRowsBuildPhysicalFamily by transporting four B1–B4 row inequalities to CommonLocalEDAnalyticLeaves. B_localED, shell receipt reconstruction and row-to-family compiler are NOT independent open leaves. [NSClayFacingBFinalAnalyticFrontier20261004Exact.agda](https://github.com/chboishabba/dashi_agda/blob/57e509d29202b85cbea10964911bd100fa818d81/DASHI/Physics/Closure/NSClayFacingBFinalAnalyticFrontier20261004Exact.agda) (8218cf43) already composes Q4+E derivative/FTC, endpoint split, negative endpoint producer and positive terminal amplitude reduction; Q5 is fallback, not prerequisite. Conditional continuum/BKM compiler exists. Its inputs and actual uniform B4/B1–3 and Q4/positive-terminal estimates are not supplied by the wrapper. Preserve refuted R823/universal W2. Newer Lean #123 head 5d011010d388ec0b98b2739ef7304048dee6a55a remains source-written; do not equate its local ODE proof with continuum continuation. Existing alternate sufficient routes need not all be proved.

This later source-body audit controls conflicting historical absence language. Source-written and reported prior local tests are not fresh kernel or physical acceptance.

## Current proof-state reconciliation — 3 December 2026

The advanced [Paper 1 on #1551](https://github.com/chboishabba/dashi_agda/blob/732ccb66236604720dd677e0c7a7fa286bafb2d7/Docs/papers/live/Paper1NavierStokesClayDraft.md) corrects the historical R752/R734 unrestricted W2: the original six-mode positive-helicity counterexample refutes it; the real radius-four witness also defeats the universal R820/R823/R825 reserve. Neither is a PDE breakdown. W1 remains unpaid; the older conditional identities are useful but not the preferred unconditional proof route.

Source-written Lean #123 constructs the actual cutoff Banach-state C1 RHS, local Picard–Lindelöf existence, modal reality on a common ball, divergence/mean invariance and integrated dissipation-tail consumers (Section 20: 1312 independent exact convolution/viscous symmetry controls). Section 21k derives pressure summability from summable raw and projected cells at a nonzero output component; at zero the pressure cell vanishes. Remaining local weld: norm-summable-to-summable coercion, actual nonzero coordinate choice and same-witness pressure decomposition. Still unpaid: arbitrary-horizon actual Galerkin continuation, uniform critical-time bound or independent valid continuation criterion, compactness/distributional PDE and regularity; Lane A needs its own whole-space transfer. Forced C/D pinned original admission and unforced breakdown certificate are separate. [cross-Clay proof ledger, through Section 21k](https://github.com/chboishabba/dashi_agda/blob/732ccb66236604720dd677e0c7a7fa286bafb2d7/Docs/roadmaps/Clay369RichCarrierGeometryForwardEndpointMaxCut20261128.md) reports missing native toolchains/original upstream inputs; no kernel acceptance. Do not use spatial E^(1/2)D^(3/2) as an integrable estimate from energy alone.

Evidence levels are independent: source-written, independently executed exact/numerical control, native proof-kernel acceptance, and external mathematical/physical validation. This editorial reconciliation does not perform a new proof run or promote any terminal claim. Earlier dated material is retained as provenance; the current boundary below controls where it conflicts.


Author: Johl Brown  
Original Paper-1 draft date: `2026-06-09`  
Modern proof-spine migration: `2026-09-13`  
A/B/C/D nomenclature correction: `2026-09-15 09:32 AEST (UTC+10)`  
Clay max-cut reconciliation: `2026-09-23 AEST (UTC+10)`  
Status: live analytic manuscript draft; conditional; non-promoting

## Abstract

This manuscript studies the original periodic Navier–Stokes signed Galerkin reduction, its exact conditional identities and its obstructions. Lane A is unforced whole-space regularity, B unforced periodic regularity, C forced whole-space breakdown, D forced periodic breakdown. The unrestricted R734/R752 W2 payment and the later universal R820/R823/R825 reserve are refuted on original finite Fourier carriers; neither is a PDE breakdown. The current construction uses actual ordered finite modal dynamics, pressure projection, reality, divergence, finite energy and tail consumers. A valid uniform critical-time budget or independent continuation theorem and continuum attachment remain necessary. A is separate; C/D original source admission and unforced breakdown have distinct verification requirements. No unconditional regularity claim.

## 1. Historical four-lane conditional Lane-B cutset (not a universal proof)

The historical R752 periodic-B interface is an exact conditional compiler, not an available universal proof:

```text
W1  cutoff-uniform signed weighted work + terminal Q_+- payment     OPEN

W2  integral R751 dyadic-difference residual >= 0                  REFUTED universally
    residual = 3*nested orbit
               - swap-paired two-dyadic-difference production
               + 3*(2nu-delta_N)*critical dissipation
    with delta_N > 0
```

The exact coordinate dictionary is now:

\[
E_{M,N}(t)=Q_{+-,N}(t),
\]

\[
W_N(T)+Q_{+-,N}(T)
=
\mathcal C_N(T)+Q_{+-,N}(0),
\]

and

\[
\mathscr A_N(t)=X_N(t)-12Q_{+-,N}(t).
\]

R734 gives the equivalent augmented-weighted W2 form

\[
[\mathscr A_N]_T-[\mathscr A_N]_0+\delta_ND_N(T)
\le 12W_N(T).
\]

R737 differentiates this literal observable on the R408 trajectory. R738
substitutes the exact R684 input-Laplacian normal form. R739 then collects the
pointwise identity

\[
\dot{\mathscr A}_N
=
P_N-2\nu d_N-12C_N+12W_N.
\]

Consequently the \(12W_N\) term cancels exactly against the W2 right-hand side.
R740 proves

\[
\dot{\mathscr A}_N+\delta_Nd_N\le 12W_N
\iff
P_N\le(2\nu-\delta_N)d_N+12C_N.
\]

Under the standard R648 reality/divergence-free/nonlinear-conservation packet
structure, R741 identifies the latter with the stronger pointwise statement

\[
\mathrm{PacketStrictSurplus}_{N,\delta}(t)
\le
\mathrm{CombinedResidue}_N(t).
\]

R742 performs the same reduction at the original spacetime level, without
requiring that pointwise strengthening:

\[
\boxed{
\int_0^T\mathrm{PacketStrictSurplus}_{N,\delta}(t)\,dt
\le
\int_0^T\mathrm{CombinedResidue}_N(t)\,dt.
}
\]

Therefore the derivative attack has resolved the representation question but
does not establish W2. The later original-carrier counterexample refutes its unrestricted form; the exact identity still identifies the failed payment.

R744--R751 sharpen that exact representation further. R744 places literal
critical production on the same complete zero-masked physical triad
enumeration used by the combined/nested orbit. R748 shows that local three-leg
energy cancellation is lawful only after swap-pairing the oriented production
cell. The paired production orbit then has the exact two-difference form

\[
P^{\rm dyad\text{-}diff}(\beta)
=
(\widetilde\lambda_k-\widetilde\lambda_q)\,
P^{\rm pair}_k(\beta)
+
(\widetilde\lambda_p-\widetilde\lambda_q)\,
P^{\rm pair}_p(\beta),
\]

where \(\widetilde\lambda\) is the zero-safe **actual dyadic critical
weight**. R749 therefore puts the W2 nonlinear gap on one local cell,

\[
G^{\rm nl}_N(\beta)
=
3R^{\rm nested}_N(\beta)
-
P^{\rm dyad\text{-}diff}_N(\beta).
\]

R750 proves the production correction vanishes whenever all three nonzero legs
lie in one dyadic shell. R751 adds the retained viscous credit and integrates
the same local carrier. R747/R746 identify

\[
\boxed{
\mathrm{W2}
\iff
0\le \int_0^T G_{N,\delta}(t)\,dt .
}
\]

This is the exact historical W2 analytic surface, not a universally valid estimate. The R742 packet-versus-combined
inequality remains an exact alternate coordinate, not a separate theorem.

W1 remains

\[
\boxed{
W_N(T)+Q_{+-,N}(T)\le B(T)
}
\]

uniformly in cutoff. The old barrier-dependent estimate
\(Q_{+-}\lesssim \|u\|_{H^{1/2}}^2\|u\|_{H^1}^2\) cannot be used to produce W1
without circularity, because W1+W2 are being used to construct the uniform
\(H^{1/2}\) barrier.

The R723/R730 direct-combined cut is an exact alternate terminal presentation.
R726 plus strict-margin literal-R406 production remain a sufficient
factorization of R730, not mandatory independent leaves.

### Historical/alternate direct-companion route

The repository also retains

```text
CommutatorOnlySpacetimeBudget568
  -> R572
  -> R503.DirectOffDiagonalBudget
  -> R415 / critical-barrier consumer
```

as a valid adjacent producer/compiler lane. It is not definitionally the
R691/R723 currency: R687 only identifies the pair-rate-lifted R568 quantity
with the R691 commutator, and the unlifted-to-lifted quantitative implication
remains open. Accordingly this chain is no longer described as the principal
live periodic analytic interface.

Historical PDF-style B1--B4 producer lemmas and the old B7 direct
`R406 = covariance` equality are not part of the current terminal cut.

## 2. Literal periodic finite-dimensional carrier

Lane B is formulated first on the exact finite periodic Galerkin carrier.
Fourier modes live on the repository's integer lattice; physical triad incidence
fixes literal resonances and output fibres; Leray projection and helical
projectors are represented in the same finite carrier; and the trajectory
owners retain the literal projected dynamics required by R406 and the later
direct-companion chain.

The helical infrastructure uses the periodic curl symbol

```math
\widehat{\operatorname{curl}u}(k)=i\,k\times\widehat u(k)
```

and the exact eigenvalue convention

```math
\lambda_+(k)=|k|,\qquad \lambda_-(k)=-|k|.
```

The finite algebra, incidence identities, swap laws, and same-object vector
identities should be read as internal theorem-bearing structure where their
owners provide proofs. Standard continuum/Haar/Bochner, limiting, or imported
analytic authority remains separately classified and is not smuggled into the
finite carrier by notation.

These periodic facts are B-specific until an explicit whole-space transfer or
separate R3 realization is constructed. They are not silently credited to Lane
A.

## 3. Optional Lane-B signed commutator / centered-Taylor producer route

This is a theorem-bearing strategy for proving C1/C2, not an independent
Clay-max-cut requirement.  The cancellation-first route preserves sign and
phase before positive majorization. R571 expands the raw inner physical interaction into four exact
helicity channels

```math
M_{\sigma\tau}
=
(\lambda_\tau(q)-\lambda_\sigma(p))
P_k(u_p^\sigma\times u_q^\tau),
```

with no estimate in the identity itself. R573/R574 attach those channels to the
modern weighted/raw directional carrier and pay the single-channel low-output
magnitude estimate. R575 shows that the four positive channel majorants collapse
to raw modal mass without an extra factor four at the majorant level.

The current highest-alpha periodic route branches **before** generic positive
recombination. On the homochiral radial-near sector, the target is to construct
the literal kernel-displacement data

```math
(y,-y,L,R_+,R_-,g_+,g_-)
```

on the same R571 carrier, then reuse the already theorem-bearing early-August
chain:

```text
paired second-order identity
  -> derivative-variation-aware second-moment bound
  -> six-three scale arithmetic
  -> R89 two-derivative payment
  -> signed inner-fibre/full-square transport
  -> R568.
```

The Fourier-leg swap `a<->b` is not identified with kernel displacement
`y<->-y` without the typed Fourier/increment realization. Likewise the R571
helical gap is not simply declared to be a physical Taylor displacement. Those
same-object seams must remain explicit.

The positive R576/R577 four-channel/Gram routes remain valid fallbacks. They are
not automatically the primary producer because they deliberately discard some
signed cancellation structure.

Important donors include:

- the July signed multiplier-difference commutator lane;
- the official torus character / weighted-increment representation;
- early-August centered first/second-moment identities;
- six-three scale arithmetic;
- R127/R128 radial/square-gap and Pluecker geometry;
- R172-R178 raw-curl dual-defect and low-output estimates.

Those are retained as ancestry and reusable mathematics, not rewritten as if
they were discovered only by the later R57x normal form.

## 4. Historical same-output Gram/covariance route

The block route identified a genuine residual and remains theorem-bearing
historical/provenance infrastructure:

```text
R179/R180   exact polarization and signed Gram ledger
R181        partner-first compression
R201        law of total Gram / covariance
R205        literal localized comparable partner cells
R206        localized compressed Gram frontier
R207        same-output carrier
R208        outer Fourier L2 carrier
R209        outputwise Gram telescope
R211        quantitative residual-payment consumer socket
R214        constant-band localization no-go / negative control
PR #890     compressed difference/PSD and complete-graph P3 exploration
```

After partner compression, the exact obstruction is the same-output
between-partner debt. R207 correctly removes cross-output covariance because
distinct Fourier outputs are combined in the outer Fourier `L^2` sum. R209
telescopes the remaining same-output debt over outputs, and R211 states the
backward-facing payment socket

```math
D_{CC}\le R_{CC}
\quad\Longrightarrow\quad
Q_{CC}\le M_{CC}+R_{CC}.
```

R214 is a negative control: even zero-width shell localization is compatible
with strictly positive aligned Gram debt. It refutes "constant shell width alone
pays covariance"; it does not refute every signed-resolvent, Schur,
Cotlar-Stein, or physically richer producer.

## 5. Why the P3 lower-separation attempt is no longer primary

For fixed-output compressed cells `B_alpha`, the exact complete-graph identity
has the useful form

```math
\mathrm{Debt}
=
(n-1)\sum_\alpha\|B_\alpha\|^2
-
\sum_{\alpha<\beta}\|B_\alpha-B_\beta\|^2.
```

This made a lower pair-separation theorem a plausible route to positive Gram
debt payment. PR #890 constructed substantial same-object plumbing around that
idea, including the literal compressed-cell difference and PSD carrier.

The route was not abandoned silently. Its exact amplitude telescope exposed a
many-to-one observable map. The repository now proves that, at fixed output,
equal velocity arguments give equal slot kernels independently of the supplying
incidence geometry. A separate geometry owner exhibits the relevant incidence
multiplicity structure, while the stronger concrete finite-Galerkin collision
witness remains separately fail-closed.

Therefore a generic theorem of the form

```math
incidence separation alone
  -> uniform positive lower bound on ||B_alpha-B_beta||^2
```

is not an admissible primary producer. The Gram route remains useful for:

- exact covariance accounting;
- residual-payment interfaces;
- negative controls against shell-localization-only arguments;
- future signed/resolvent producers with additional physical state information.

It is historical/alternative, not erased.

## 6. Weighted/nested commutator and full-square normal form

The modern weighted route preserves the signed commutator before applying
positive envelopes. R294 proves the swap-invariant weighted mixed-commutator
collapse. R545 then performs the spectator factorization, and R567 reduces the
live normal form to one forcing full square after the exact transpose and
amplitude identifications. R568 names the resulting cutoff-uniform spacetime
producer.

```text
weighted signed commutator
  -> fixed spectator fold
  -> complete ordered/full-square carrier
  -> one forcing full square
  -> R568 cutoff-uniform spacetime producer
```

The nested Schur route and R575/R576/R577 positive reductions remain useful
fallback compilers/donors. Their existence does not turn the direct signed
producer into a solved theorem.

## 7. Direct companion and literal R406 same-object lineage

Representative owners include

```text
NSTriadKNOneCancellationPaysRemainderAndCriticalRound414Exact.agda
NSTriadKNDirectResolventIntegratedCompanionRound500Exact.agda
NSTriadKNDirectResolventSignedCrossToR415Round503Exact.agda
NSTriadKNRound104ToLiteralR406CriticalSliceRound507Exact.agda
```

The direct route proves that the literal R406 remainder integral is the same
quantity consumed by the direct companion, with the exact factor four carried
through the compiler:

```math
F_N^{R104}
\equiv
\int_0^T R406(N,t)\,dt
\equiv
4\,C_{\rm direct}^{\rm integrated}(N,T).
```

The precise lesson is

```text
C_direct constructed != C_direct uniformly paid.
```

The construction/same-object weld is not the analytic R568 estimate.

## 8. Current terminal compiler and alternate direct-companion chain

The current terminal compiler is:

```text
W1: weighted + terminal Q_+- cutoff-uniform payment
W2: integrated R751 dyadic-difference residual >= 0
  -> R747 / R746 / R742 / R734 / R730 exact coordinate compilers
  -> uniform critical barrier
  -> standard periodic compactness / continuation source boundary
```

R741 additionally exposes the stronger pointwise producer

\[
\mathrm{PacketStrictSurplus}_{N,\delta}(t)
\le
\mathrm{CombinedResidue}_N(t),
\]

but the pointwise form is not mandatory: R742 preserves exact equivalence with
the original integrated W2 leaf.

The older direct-companion chain is retained as an **alternate** route:

```text
CommutatorOnlySpacetimeBudget568
  -> NSTriadKNDirectLeafACompilerRound572Exact
  -> R503.DirectOffDiagonalBudget
  -> R415 / critical-barrier consumer
```

R572 is still a valid compiler, but R568 is not the canonical current analytic
leaf. The nested Schur/R577 branch is likewise retained as a fallback producer
route rather than promoted over the R752 frontier.

## 9. MathematicalStatus, StatementStatus, and CertificationStatus

The paper uses three independent coordinates.

- **MathematicalStatus**: what theorem/identity/conditional implication is
  actually source-written.
- **StatementStatus**: whether the manuscript/interface states the current
  theorem boundary accurately.
- **CertificationStatus**: whether a validation root exists, whether a workflow
  targets it, and whether an observed commit-specific proof-checker success
  receipt has actually been recovered.

A configured workflow is not itself a kernel receipt.

| owner / tranche | role | MathematicalStatus | StatementStatus | CertificationStatus |
| --- | --- | --- | --- | --- |
| canonical four-alternative owner | A/B/C/D source/formulation split | typed lane/source statuses and C/D->A/B firewall | current | source-written; external source receipt is not an independent DASHI rerun |
| R101-R132 selected frontiers | early physical/commutator milestones | theorem-bearing selected roots | historical support | validation roots/workflow targets exist for many selected milestones; commit-specific receipts vary |
| R185 | three-class Gram reduction | constructed reduction; terminal payment open | retained predecessor | validation root/workflow target recorded; head-specific receipt not assumed here |
| R193 | complete dynamic/external-cell frontier | constructed source chain; terminal promotion false | retained predecessor | cumulative validation root/workflow target recorded; head-specific receipt not assumed here |
| R200-R202 | homogeneity-correct quartic frontier / Gram residual API | constructed reduction interfaces; residual payment open | historical modern-predecessor support | focused workflow targets recorded; historical PR-head Agda success receipt not assumed here |
| R207/R209/R211 + #890 | same-output debt/P3 infrastructure | exact debt/difference algebra; generic incidence-only separation route not primary | historical/alternative | source-written components; stronger physical collision/no-go remains separately fail-closed |
| R214 | constant-band no-go | negative control proved | historical/current negative control | source-written; no extra promotion inferred |
| R500 | integrated direct companion | same-object weld closed modulo explicit integration authority | current Lane-B spine | certification tracked independently |
| R503 | direct companion -> R415 compiler | compiler constructed; direct budget itself still open | alternate Lane-B producer/compiler spine | certification tracked independently |
| R568 | commutator-only spacetime leaf | interface constructed; producer payment open | historical/alternate Lane-B producer lane | no producer receipt until an inhabitant is actually proved |
| R572 | direct leaf-A compiler | constructed given listed receipts | alternate Lane-B compiler | source/workflow status does not constitute R568 proof |
| R733-R736 | Q_+- endpoint weld and shared-weighted two-leaf recut | exact coordinate reductions; W1 open, unrestricted W2 refuted | historical Lane-B frontier precursor | source-written; head-specific kernel receipt not claimed here |
| R737-R743 | augmented derivative, cancellation, packet/combined W2 normal form | derivative and same-object reductions source-written; unrestricted payment refuted | historical frontier precursor | source-written/static-audited; no fresh kernel receipt claimed |
| R744-R752 | complete physical carrier, swap pairing, two actual dyadic differences, same-shell vanishing, integrated residual | exact carrier reductions closed; W1 and residual nonnegativity open | **current Lane-B analytic frontier** | source-written/static-audited; no fresh kernel receipt claimed |

This table is intentionally conservative. Later validation work may upgrade a
`CertificationStatus` without changing the underlying mathematical theorem.
Conversely, citation or prose cannot upgrade either mathematics or
certification.

## 10. Lanes A, C, and D

### Lane A — unforced whole-space

Lane A is not a corollary of this periodic manuscript. Its immediate programme
job is to freeze its own current producer/compiler/terminal-consumer cut. Any
reuse of the periodic route requires an explicit R3 transport or a genuinely
carrier-independent theorem.

### Lanes C/D — forced breakdown verification/provenance

The repository carries a typed source reconstruction of released forced
breakdown results. C/D work is BIDI verification: source lineage, exact
hypotheses, dependency closure, same-object carrier integration, and independent
checker receipts where available. These lanes do not establish or refute
unforced A/B merely by sharing the Navier–Stokes equations.

External mathematical discovery credit remains external. DASHI credit is
restricted to its reconstruction, verification, transport, and provenance
work. Prize/publication/acceptance status is a separate external-governance
coordinate.

## Historical/alternative A1-A9 route

### Historical context

The original live Paper-1 draft was dated `2026-06-09` and titled
*Navier-Stokes Blowup Reduction Through Tail Flux Control*. It organized the
argument as the `A1-A9` ESS/Abel-defect/tail-flux route. Its governing seam was

```text
d/dt E_{>K}(t) = -D_{>K}(t) + F_{>K}(t),
theta(K,t) = |F_{>K}(t)| / D_{>K}(t).
```

It treated blowup exclusion as a dynamically selected high-tail domination
problem.

The live June frontiers were the coupled `A1/A3` quantitative
localization/stationarity package and the independent `A4` physical-to-Fourier
support-richness transfer. Candidate rates and constant tables were recorded as
targets, not silently promoted theorem inputs.

### Why it is no longer the primary Paper-1 organization

The route was not discarded because it was fraudulent or useless. It was
superseded as the primary manuscript spine because later construction
archaeology produced a shorter same-object route from the literal R406 remainder
through the direct companion to a single live R568 spacetime budget, followed
by the already-existing R572/R503 compiler chain.

The A1-A9 programme remains valuable as historical provenance, diagnostics,
alternative reductions, and a record of what the ESS/Abel/support-richness
assumptions would have needed to pay. The Round62 Com/Schur interface is
retained for the same reason.

### Historical claim firewall

Nothing in this migration retroactively declares an earlier route proved or
failed more strongly than its own source state supported. Later external or
internal results receive their own mathematical credit; earlier DASHI objects
receive only the ancestry/priority statement supported by dated source.
Citation does not import proof or certification.

## Current roadmap — original A/B carrier and critical continuation

1. Pay native proof elaboration of the actual finite polynomial Galerkin RHS, local existence, reality/divergence/mean preservation and finite energy/tail source consumers, then actual continuation on arbitrary compact time intervals.
2. Attach pressure summability to the actual raw/projected ordered cells and same-witness pressure decomposition, retaining the zero-output branch and nonzero coordinate witness.
3. Derive a valid cutoff-uniform signed critical-time budget (N2e or another independently valid continuation criterion), and prove compactness, the actual distributional PDE and smooth continuation. Ordinary energy does not bound the required time integral of a spatial D^(3/2) majorant.
4. Lane A requires the independent Euclidean measure/continuation weld. C/D retain original pinned external source admission; unforced breakdown requires a separately verified literal continuum profile and interval certificate.
5. Preserve negative controls and source attribution. No native or external acceptance is inferred from the source-written statements.

Controlling source: [Section 21k and prior sections, #1551](https://github.com/chboishabba/dashi_agda/blob/732ccb66236604720dd677e0c7a7fa286bafb2d7/Docs/roadmaps/Clay369RichCarrierGeometryForwardEndpointMaxCut20261128.md).

## Historical R752 roadmap (retained for provenance; superseded)

The September proposal was the following conditional proof-search order; its unrestricted W2 premise is refuted.

```text
W1
  prove cutoff-uniform signed
  W_N(T) + Q_+-,N(T) <= B(T)

W2
  prove, with delta_N > 0,
  0 <= integral G_N,delta(t) dt

  where the literal local nonlinear carrier is
    G_nl(beta)
      = 3 * NestedOrbit(beta)
        - PairedDyadicTwoDifference(beta)

  and
    PairedDyadicTwoDifference(beta)
      = (lambda~_k - lambda~_q) PairPower_k(beta)
        + (lambda~_p - lambda~_q) PairPower_p(beta)

  plus the retained viscous credit
    3 * (2 nu - delta_N) * d_N(t)

W1 + W2
  -> R747/R746/R742/R734/R730 exact compilers
  -> uniform critical barrier
  -> standard periodic compactness / continuation
```

R750 gives one exact support simplification before estimation: on same-shell
nonzero triads the two dyadic production differences vanish identically, so
the local nonlinear cell reduces to (3R^{\rm nested}). This is **not** being
promoted to an exhaustive shell partition; the repository's full absolute
geometry partition remains separately open.

The R737--R740 derivative experiment remains a completed no-shortcut result:
the R684 input-Laplacian (W_N) term cancels exactly from local W2. Likewise,
the finite critical-norm equivalence machinery does not justify replacing
signed dyadic coefficient differences by physical mode-norm differences.
Any reuse of this residual requires an independently justified restriction or a new valid estimate; the universal payment cannot be assumed.

Alternate/historical producer work remains available but is not the primary
queue:

```text
R571 centered/Taylor
  -> second-moment / six-three / nested signed machinery
  -> R568
  -> R572
  -> R503/R415
```

In parallel:

```text
Lane A: independent whole-space terminal cut and named-field search
Lane C/D: released-proof BIDI verification/provenance, non-discovery
certification: tracked orthogonally
```

Broad archaeology is no longer a proof step. Historical/certification audits
should proceed from named unpaid fields, while failed and superseded routes stay
visible as provenance.


## 2026-11-20 — canonical #1444 reconciliation (NS)

All new Clay proof work is routed to PR #1444; older PRs and numbered rounds are historical theorem donors, not competing endpoints. Steelman the literal endpoint, BIDI, reverse solve, weld existing producers, then local verification. Use SymPy for exact independent arithmetic/physical controls; this is not Agda kernel acceptance.

The R664/R665/R685 collinear heat-flow regression, originally committed at 08996708ed951abcd3b21bd89b8c63646fc17c05, is preserved at `scripts/check_ns_collinear_rate_kernel.py`. Local SymPy execution was repeated: N=5, K=2, k=(5,0,0), 726 ordered incidences, two active mixed cells, W(0)=-56 nu, n W(0)=-40656 nu, and W=-d|M|²/dt for this exact unforced real Fourier heat flow. This is only a historical signed-kernel positivity negative control, not a new current collar gate, not a C2 refutation, and not the original rational Agda trajectory weld.

The later R737–R752 cancellation and R828–R853 selected reserve decision supersede that local route. `NSTriadKNR650CanonicalSelectedRateNormalFormRound853Exact` provides the same-object general selected rate 6(12 C_coh - P + (2 nu - delta) D). The selected negative reserve decision still requires the original real trajectory attachment and verified authority; do not revive an unconditional reserve assumption. The positive-B alternative `NSClayFacingBLiteralRowAnalyticMaxCut20261004Exact` consumes four literal row inequalities B1/B2/B3/B4 on the original R236 graph; `NSClayFacingBLocalEDCompilerMaxCut20261004Exact` already aggregates c1+c2+c3+c4 on the common ED currency. Local-ED allocation is not a fifth analytic leaf. This updates routing of older sections without deleting their historical provenance. No new universal estimate, continuum theorem, or Clay promotion follows.


### 2026-11-20 — R236 signed regional moment execution

The original covariance owners remain authoritative: NSTriadKNFiniteBipartiteCovarianceExact.bipartiteClosedForm, NSTriadKNFixedOutputCoherentCovariancePairDifferenceExact.pairDifferenceClosedForm, and the physical critical-touching bipartite attachment NSTriadKNPhysicalCriticalTouchingDefectBipartite20261007Exact. No replacement Agda owner is introduced.

The B1–B4 signed block consumer uses minus the original pair term. For region A retain (n_A,R_A,W_A,V_A) = (count,sum rate,sum work,sum rate*work). Its diagonal is R_A W_A - n_A V_A; the cross block is R_A W_B + R_B W_A - n_B V_A - n_A V_B. All six blocks can be evaluated in O(n) arithmetic operations and twelve scalar accumulators, given original classified cells, rates and work. This is consumer-sufficient, not a reconstruction of the incidence geometry or a bit-complexity bound. Zero-work cells must retain count and rate: (r,w)=(1,2),(3,0) give signed cross contribution 4, not 0. Do not prune them without preserving those moments. The original row geometry remains needed for analytic estimates.

Local `python scripts/check_ns_r236_moments.py` passed 81 symbolic tag assignments, 520 rational fibres, all six blocks and total, and two negative controls (zero-work pruning and non-injectivity). This is independent exact algebra on supplied tags/rates/work, not a replay of the physical classifier or a cutoff-uniform B1–B4 proof. No Clay promotion or kernel receipt. All work lands in #1444.


### 2026-11-20 — exact R236 lattice count and input-mass compression

The source-native physicalOutputFiber is the ordered integer cutoff cube intersected with its reflection about k/2. For cumulative radii a,b, each axis has L=max(-a,k_i-b), U=min(a,k_i+b); empty intersections give zero. Count is the product of interval lengths. Input mass J=sum(|p|²+|q|²) follows from the telescoping polynomials F1(x)=x(x+1)/2, F2(x)=x(x+1)(2x+1)/6: each axis contributes 2ΔF2-2k_iΔF1+k_i² length, multiplied by the other two axis lengths. The two-shell inclusion-exclusion then yields exact count and mass per shell pair; route by existing R236 tags. The actual NSTriadKNPhysicalScaleTrichotomy / Round25/63 comparisons are strict j+3<j', with precedence LH, HL, HH, CC. Shell zero includes zero and unit modes. The final shell is clipped at N; outputs outside N have empty fibres. Existing NSPeriodicFarLowShellIntersectionCount and NSPeriodicNearShellOverlapCount do not replace these exact weighted counts.

Local SymPy 1.14.0 regression scripts/check_ns_r236_lattice_moments.py passed 2600 literal fibre comparisons, three symbolic telescoping identities, all region classes, reflection and strict collar controls. At N=5,k=(5,0,0), core count=726 and input mass=42350. At N=2^20,k=(5,0,0), total count=9223363240747073532 with 441 shell pairs; no explicit large fibre enumeration. O((1+log N)^2) arithmetic operations per output for geometric moments only; no bit-complexity or all-output complexity claim. For physical decay rate multiply mass by viscosity, but the literal R236 row uses input mass prior to viscosity. Counts and mass cover zero-work cells; sparse W,V still depend on the actual mixed-product fold and coherent work. The classifier is a source-transcribed Python consumer, not an Agda execution; both comparison routes share it. No B1–B4 inequality, new Clay endpoint, or kernel acceptance follows. Canonical PR #1444 only.
