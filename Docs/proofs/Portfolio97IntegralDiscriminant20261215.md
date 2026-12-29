# Portfolio97 — original Kummer H¹ is the A₂ discriminant group, with crossed reflection and exact fundamental weight

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. This is a source-preserving continuation of [Portfolio90 nonabelian Kummer](Portfolio90NonabelianKummerCarrier20261215.md), [Portfolio92 original cyclotomic pants](Portfolio92PantsFrobeniusParity20261215.md), [Portfolio95 dual pants](Portfolio95DualPantsArithmetic20261215.md), [Portfolio96 charged Kummer dual](Portfolio96ChargedKummerDual20261215.md). Original integral Kummer owner `DASHI/Unified/CubicKummerIntegralResidualExact.agda`, original C3 type `DASHI/Algebra/TriadicDepthOneCharacters.agda`, original Base369 geometry `DASHI/Foundations/Base369CyclotomicPantsRefinementExact.agda`. This is a constructive integral cohomology-to-discriminant weld, not the full field-theoretic/absolute arithmetic comparison or an unproved claim of priority for classical root lattice and cyclic cohomology. Classical A2 root/weight discriminant, 2-periodic cyclic resolution, and exact integer Smith theory retain prior-art authority (Bourbaki Lie Groups and Lie Algebras, Brown Cohomology of Groups, Serre Local Fields). Original JMD and other source ownership unchanged.

## 1. PR source receipt

Inspected latest 40 open PRs and pinned current #1567 8a752403, #1548 dfa56361, #1590 44088c2e, #1589 02b3a862, #1597 0c8d4489 and neighboring #1594/#1598/#1599. Latest YM PM17–18 supplement extends actual physical marked score to finite Peter–Weyl spans and reducible unitary representations under specific guards, retaining L5.b/c OPEN; preceding PM16's small coupling block comparison is not the full isotropic endpoint. Original PNP #1548 retains collective matching charge and the open C1 full64 resource acquisition, no universal gain. Original FM Portfolio95OriginalFMQualification20261215: 270 sampled original rows and one replayed positive MEMBER passed; bounded marked M125/G25/h5 remains UNKNOWN_RESOURCE. Preserve the actual source implementation and donor status. This pass focuses on the original integral nonabelian Kummer cohomology, the source's exact 369 `C3Phase`, and its real discriminant, not a new terminal criterion.

## 2. Original integer matrices and unimodular identity

Use the original standard A2 root lattice V={(u,v,w) in Z³ : u+v+w=0}, with basis e1=(1,-1,0), e2=(0,1,-1). In this basis:
    T = [ 0 -1 ; 1 -1 ]       (three-cycle)
    S = [ 1  0 ; 1 -1 ]       (reflection)
    Delta = T-I = [-1 -1 ; 1 -2].
The actual Euclidean Gram matrix is G=[2 -1;-1 2]. Define
    U = [-1 1;0 -1], det U=1.
Then G=U Delta by direct integer matrix multiplication, with det Delta=det G=3. This is an actual lattice equality, not an F3 cardinal-count comparison. The original source already shows norm N=I+T+T²=0 and im Delta = {(x,y) in Z² : x+y=0 mod3}; the new identity gives the independent Gram image G Z²={(a,b) : a-b=0 mod3}, with U mapping the former onto the latter. Explicitly the induced scalar quotient map is (x+y) -> -(x+y) mod3, since (Ux)_1-(Ux)_2=-(x+y)+3y. Both cokernels are Z/3, and their original integer quotient representatives are retained.

## 3. Actual cyclic H¹ is the A2 discriminant, not merely the same size

With T the specified original generator, cyclic group cohomology gives H¹(<T>,V)=ker N/im Delta=V/Delta V because N=0. Let V#={y in V tensor Q : G y in Z²}. Since U is integral unimodular and G=U Delta, G y is integral iff Delta y is integral, so
    V#=Delta^-1 Z²,
    V#/V=Delta^-1 Z²/Z².
The map
    Phi : [x] in V/Delta V -> [Delta^-1 x] in V#/V
is well defined (changing x by Delta z changes the weight by z), injective, surjective, and gives an exact isomorphism of three-element groups. This identifies the original nontrivial H¹ obstruction as the actual root/weight discriminant class, not a new third mathematical entity. The choice of generator T and the chosen integral root chart are declared.

The original fundamental-weight numerator v=(1,2) has Delta v=(-3,-3) and G v=(0,3). Its class w=v/3 belongs to V#, not V; the lattice discriminant pairing evaluates
    (w,w)_G = (vᵀGv)/9 = 6/9 = 2/3 modulo Z.
This is a perfect Q/Z-valued linking pairing on V#/V ≅ Z/3, not a positive Hilbert product or a nonsingular F3 reduction of the original Gram. Its nonzero value prevents silently discarding the integral one-third precision.

## 4. Original Bockstein generator maps to the fundamental weight

The original cyclic Bockstein from 0 -> V --3-> V -> V/3 -> 0 sends a class of invariant v mod3 to [Delta v /3] in H¹. For the original hidden fixed vector v=(1,2) mod3, Delta v=(-3,-3), so b=(-1,-1) and q_H1(b)=b_1+b_2=-2=1 mod3. Then
    U b=(0,1),     Delta^-1 b=G^-1 U b=(1/3,2/3)=w.
Hence the original Kummer hidden invariant is exactly the numerator of the discriminant fundamental weight, and its Bockstein image is exactly the corresponding root/weight class. Its linking self-value is 2/3, not zero. The two possible nonzero generators differ by sign; this is a chart-respecting isomorphism, not canonical without the selected root/rotation identification. The integral extension does not split merely because its mod3 invariant exists.

## 5. Critical S3 compatibility: cohomology reflection is crossed

An often-missed trap is to act on a representative of H¹ simply by the root reflection S. As a vector, S sends the original quotient q=x+y to -q, apparently giving a sign representation. But H¹ has a cocycle defined against T. Since S^-1 T S=T^-1, a 1-cocycle f is transported as
    (S·f)(T)=S f(T^-1) = -S T^-1 f(T).
Thus the correct reflection on H¹ representatives is J=-S T^-1=[1 -1;0 -1], NOT S. Direct integer multiplication gives
    Delta S = J Delta,
    Delta^-1 J = S Delta^-1.
The map Phi intertwines the actual crossed H¹ reflection J and the natural reflection S on the dual lattice, exactly (not just modulo 3). On the quotient q, J fixes q, as does the S action on the discriminant. The original rotation T also intertwines since Delta commutes with T. This gives a genuine S3-equivariant isomorphism once H¹ is supplied with its correct cocycle action.

The original mod3 `(q,h)=(x+y,x)` coordinate has
    deltaReduced(q,h)=(0,-q),
    changeU(q,h)=(-h,q+h),
    gramReduced(q,h)=(q,-q),
    twistedReflection(q,h)=(q,-q-h),
    discr(q,h)=-(q+h).
The exact source lemma `discriminantChange` is discr(U v)=-cohomologyCoordinate(v). The exact `deltaReflectionTransport` and `deltaRotationTransport` tie this finite observation to original Kummer.rotate and Kummer.reflect. The same source now also has literal closed **integral** `Data.Integer` certificates for `originalGramIsUnimodularDifference`, `originalCrossedReflectionIntegral`, rotation commutation, both determinant-three calculations, unimodular determinant one, and the original Bockstein/Gram/covector vectors. They are direct closed matrix computations, not a formal general-group-cohomology or dual-lattice equivalence theorem. The latter constructive argument and independently executable integral oracle are written explicitly here.

## 6. Geometric and BIDI consequence without false identification

Forward: the original nonabelian cubic-root S3 action and original integer root lattice. Shared requirement: preserve both the integral Gram discriminant and the source cocycle-generator orientation. Backward: the actual fundamental weight w with perfect Q/Z linking and exact cross-reflection, and the separate original Base369 pants/socle coefficient readback of Portfolio92/95.

The root/weight obstruction is one genuine ternary coordinate and can be represented in the original `C3Phase` syntax, but **no typed identification** is made between the cyclic H¹ quotient and an arbitrary 369 finite address, between this p3 discriminant and the p5 Fontaine–Messing PD/syntomic complex, or between integral group cohomology and absolute arithmetic/shtukas. A future same-object field/filtration comparison must map the actual generator, one-third denominator, S3 action and period to actual cochains and preserve the original receiver. The prior Portfolio96 sign-valued pairing on V/3 is a different object from the present Q/Z-valued discriminant pairing; both are correct, and their apparent discrepancy is the integral lift, not a contradiction.

For PNP: a hidden cohomology coordinate is an exact countercontrol against lossy affine summaries, but it neither supplies original productive refusal acquisition nor a polynomial C1. For YM/NS/GR and physical Hilbert: no physical positivity, original Wilson signed response, spectral suppression or continuous PDE bound follows from a finite root discriminant. Preserve source-specific PM17–18 and all existing P.408 or NS endpoint guards.

## 7. Execution and acceptance

Exact connector V8 `scripts/check_portfolio97_discriminant_bockstein.js`: 13 integer matrix identities; 5,766 pointwise integral lattice checks; 3,844 rational inverse/dual action identities; 13,122 scoped cohomology/discriminant quotient comparisons; 66,434 complete modular fixed-vector enumeration checks through modulus 243; 7 Bockstein/weight/linking checks; 3 negative reflection controls. Independent container-local SymPy matrix, inverse, tensor, rational weight and linking calculations PASS. Finite original Agda module `DASHI/Unified/CubicKummerDiscriminantBocksteinExact.agda` reuses the original C3/Kummer sources and proves the mod3 transporter, quotient, involution and generator equations by complete constructor clauses, **and** writes the literal integral matrix factorization, crossed reflection, determinants and Bockstein vectors as closed `Data.Integer` equalities. It is imported by `DASHI/Unified/Everything.agda`; **Agda kernel unavailable and not claimed**. No CI, workstation run, native FM solver, typeset acceptance or terminal Clay theorem. Historical/collaborative authorial authority unchanged.

## 8. Next actual proof cut

An integral filtered comparison from the actual Kummer root/weight lattice and the original arithmetic FM complex, with a specified map respecting 3-adic and 5-adic base rings (which are different): no direct map exists merely from matching ternary or signed five-phase counts. Short of that, compute a genuine same-prime integral higher-depth Galois cochain/restriction map for the Kummer tower, with actual primitive Frob/inertia and generated cochains. For YM remain exclusively on original signed isotropic B2/L5, not this arithmetic donor. For PNP remain original productive uniform C1.

## 9. Concurrent YM PM19–21 source reconciliation (independent lane)

The specialist #1589 advanced after the initial 40-PR inventory to head 8eee03b0. Read its complete PM19–21 supplement in `Docs/physics/YMClayP408PhysicalMarkedScore20261215.md`. PM19's compact heat-kernel comparison extends PM16's full interacting weak-spatial column contraction to all compact connected admitted G for s<=1/(256m), m=O_G(beta), with original gauge-invariant mark and holonomy guards. PM20 reverses the original finite-span mark only to the proved anchor and retains cap/positive endpoint guards, producing no strict crossing exclusion. PM21 uses actual SU2 frozen raw links to construct a strong-coupling worst-boundary spatial row obstruction (four legitimate opposite-neighbour influences, each TV approaching one), so no naive worst-case full-column Dobrushin contraction at isotropy can pay L5. These exteriors have original strong-path rare costs; their marked signed collective contribution remains unbounded. Specialist reports 1,624 local exact assertions, not replayed in this portfolio; Lean source kernel unchecked. This is a meaningful negative-control donor for source-specific BIDI, **not** an arithmetic/physical carrier identification or a Yang–Mills counterexample. Both Clay flags false; L5.b/c remains OPEN.

