# Pleccative terminal closure — 2026-12-08

Scope: selected commutative three-ray cancellation (same ray adds, distinct rays subtract retaining dominant sign), and cyclic multiplication. The informal Snowval original three-branch drawing does not prescribe a complete operation table. Math Scribbles and other variants are not automatically equivalent. Prior art Basrak (2010), Golden/von Eitzen, and Aliaga-Rojas et al. arXiv:2512.05421 retain attribution. Classical Eisenstein arithmetic is not claimed as new.

## Existing owners
- PR #1567: DirectionalMultisignResidualExact, BasrakPolySignThreeExact, DirectionalAntipodalFiveCompletenessExact, ResidualAlgebraTransportExact, FactorsThroughCompletenessExact, PolySignArbitraryBaseResidualExact; rational source parity and cyclic product already source-written.
- PR #1582: LoewnerBishopDirectionalObserverExact (constructive real antipodal identity), LoewnerBishopEisensteinChartExact (actual complex coefficient chart), and existing J+1 / intersectional receivers. Do not duplicate.
- E8, analytic Loewner, finite-field and ramified history extensions are separate consumers, not gates to basic arithmetic.

## New decisive obstruction
In an arbitrary associative unital additive target, if a+b=b+c=a+c=c+b=0, then a=a+(c+b)=(a+c)+b=b and a+a=0. The same argument gives a=c. For each magnitude r, an additive source-preserving map must identify its three signs. If every r has a half, same-ray doubling gives image(r)=image(r/2)+image(r/2)=0. This requires neither target cancellation nor commutativity. See PleccativeAssociativeCollapseExact.agda (source-written; kernel not executed).
For integral nonnegative magnitudes, every image is n times the common image of 1, whose double is zero. The magnitude parity map is a homomorphism to Z/2 for both source operations: |m-n| and m+n have the same parity, and cyclic multiplication multiplies magnitudes. Hence Z/2 is the universal associative additive reflection (and the universal unital ring reflection for the integral source); for divisible rational/real magnitudes the reflection is trivial. The exact Eisenstein lift is deliberately NOT a source-operation-preserving embedding of the coarse addition.

## Exact antipodal image, norm and future distinction
Represent x by a labelled triple modulo common translation. Subtract the median. The result has one positive upper gap p, one negative lower gap -q, with remaining coordinate zero (ties allowed). Thus x=p e_i-q e_j; both gaps nonnegative, and distinct labels when both nonzero. Zero labels are immaterial. Conversely any such pair yields a triple of this form, so the paired observer image is exactly these pairs. This is an image theorem, not a new ring.
For distinct directions, norm N(x)=p^2+pq+q^2, also N(a+b omega)=a^2-ab+b^2. The conjugate is (a-b)-b omega, so x inverse equals conjugate(x)/N(x) for nonzero x over Q or R. Multiplicativity follows by conjugation in the original commutative ring. The positive norm does not imply invertibility in all finite coefficient rings or over Z.
For x != y, at least one of C(x-y), C(y-x) is nonzero by antipodal reopening. Translation by -y or by -x distinguishes x and y against C(0)=0. The original contextual observer therefore has equality as its full additive-translation congruence; no nontrivial coarse quotient preserves all such contexts. These two distinguishing contexts depend on the pair.

## P0 / acceptance
1. Selected rational source addition and cyclic multiplication: existing proof bodies; strict kernel replay needed.
2. Universal associative obstruction: new safe Agda proof body; strict kernel replay needed.
3. Exact pair image, norm/division, integer parity universal property, additive-context separation: proofs above; attach direct native statements to existing owners, no duplicate arithmetic.
4. Constructive real chart and paired reopening: existing #1582 proof bodies; real ordered parity if explicitly required and kernel replay outstanding.
5. Literal reel equivalence: only if an actual full authoritative operation table is acquired. Distinguish alternative rules; never claim universal equivalence to the meme.
6. No native product/runtime, E8, PDE, or physical acceptance is implied by this arithmetic result.

## Independent regression
scripts/check_pleccative_terminal.py: executed locally with Python Fraction, assertions enabled. PASS 169 codes (168 nonzero inverse checks), 28,561 ordered norm/context pairs, 1,369 integral parity addition/product pairs. Local git blob 28e86d73bb01da1c6d404cc6675a35c4fe5a2af5. This finite control does not establish the universal statements alone. Agda unavailable here; no CI. Run the existing source owners and new module locally in the pinned project environment, with the usual 90-second per-stage timeout/checkpointing, then report actual compiler diagnostics. Do not promote acceptance before execution.

## Native attachment follow-up — 2026-12-08

Supersedes P0 item 3's source-writing gap. Existing owners inspected at 3beae20e99bfec8becbb35d57c10ac8a9c6ca518. No replacement arithmetic or new axioms.

- `PleccativeTerminalArithmeticExact.agda`: original Eisenstein norm multiplication, explicit nonnegative squares and zero separation via the existing C3 cyclotomic donor, inverse for every nonzero rational value by concrete coordinate transport to Monster3BCyclotomicNonzeroInverseExact, two-sided inverse and divide, contextComplete on the literal directional observer, GapImage with six ordered labels and nonnegative magnitudes, imageForward/imageReverse for the complete actual antipodal image, all six gap norm formulas.
- `PleccativeIntegralParityReflectionExact.agda`: recursive natural sum/gap/product parity; unique associative factor on Bool (xor/and), including product given source unit square and target zero annihilation.
- `PleccativeIntegralSourceBridgeExact.agda`: recursive exact rational embedding with addition/product/nonnegativity, simultaneous cancellation preserves B.different, all nine source addition cases and cyclic product, exact magnitude uniqueness under actual rational ray equality (so parity is well-defined on the image), actual source homomorphism instantiates the universal factor and product. No claim that the exact Eisenstein *fine* addition has a nontrivial parity homomorphism agreeing with the coarse rule.

Independent new local checker `scripts/check_pleccative_native_attachment.py`: PASS 1,944 reverse/norm instances, 5,625 integral source addition/product/parity pairs, 73 distinct exact ray values. Committed Git blob 256b1ce26bd148112ab02d852e4cd93c10f07644 matches local git hash-object. Previous terminal checker also replayed (169 codes, 168 inverse checks, 28,561 norm/context pairs, 1,369 parity pairs), blob 28e86d73bb01da1c6d404cc6675a35c4fe5a2af5. Finite exact Python reference only, not execution of the Agda proof terms. Neither agda nor lean executable found in this environment; no CI or merge.

Remaining acceptance: strict pinned Agda replay in dependency order (existing Basrak/rational and cyclotomic donor modules, PleccativeAssociativeCollapseExact, PleccativeTerminalArithmeticExact, PleccativeIntegralParityReflectionExact, PleccativeIntegralSourceBridgeExact, existing constructive-real/complex chart). Use 90-second per-stage cap/checkpointed resume with the repository's local configuration; actual elaboration diagnostics govern fixes. Source-writing complete for the selected rational/integral lemmas in item 3, not kernel certified. Explicit all-real ordered source rule parity and exact reel transcription remain separately scoped as before; do not promote these from the rational proof. Native Rust product/runtime is not a prerequisite of this mathematical endpoint and is not claimed.
