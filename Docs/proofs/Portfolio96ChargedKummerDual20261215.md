# Portfolio96 — source-matched Kummer A₂ duality, orientation charge and the 369 ramified tensor

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Companion to [Portfolio90 nonabelian Kummer](Portfolio90NonabelianKummerCarrier20261215.md), [Portfolio91 odd cutoff charge](Portfolio91ChargedOddArithmetic20261215.md), [Portfolio92 original pants refinement](Portfolio92PantsFrobeniusParity20261215.md), [Portfolio95 dual pants arithmetic](Portfolio95DualPantsArithmetic20261215.md). Original finite owner: DASHI/Unified/CubicKummerIntegralResidualExact.agda (0afc5547dd5c6daecfcd1a7a0af13ddc7f93ffb3); original C3 arithmetic: DASHI/Algebra/TriadicDepthOneCharacters.agda (2b83e11e59122260136d0a98781bd72b11ccc467). This pass adds no number-field identification, positive Hilbert product, unrestricted PNP complexity, physical Yang–Mills gap or AP199. Classical A2 root/weight lattice, root discriminant, determinant, modular representations, cyclic Bockstein and tensor-product pairing retain classical prior-art authority. Exact finite adaptation to the original DASHI Kummer carrier and explicit original 369 comparison are the new source-specific weld.

## 1. Latest PR audit, controlling original objects

Searched the latest 45 open PRs in chboishabba/dashi_agda, inspected latest #1548 (6bda0d17), #1589 (2ac05635), #1590 (2efea1cd), #1567 (3dfc2ad6), #1597 (0c8d4489) and original nonabelian Kummer proof. #1548's new paid collective matching-charge leaf filters original exterior admissions but full64/C1 remain open. #1589 PM16 provides a full nonlinear block-column estimate on a restricted coupling interval s<=1/(256m); no isotropic B2/L5 exclusion. #1590 remains the pleccative arithmetic owner. Nothing in these PRs authorizes promotion of the two main Clay endpoints. Concurrent Portfolio95 original-FM qualification now reports 270 sampled original production-row comparisons (plus a produced-boundary MEMBER with original replay) passing on byte-matched source slices. Its bounded original M125,G25,h5 marked run remains UNKNOWN_RESOURCE. This is finite genuine-source qualification, not a general FM equivalence or AP199 proof.

## 2. Original integral Kummer A₂ and the exact bad-prime obstruction

The original standard root lattice is V={(u,v,w) in Z^3: u+v+w=0}, basis e1=(1,-1,0), e2=(0,1,-1). Original source matrices tau=[[0,-1],[1,-1]] and sigma=[[1,0],[1,-1]] implement 3-cycle and a transposition. The integral Euclidean Gram form is G=[[2,-1],[-1,2]], preserved by both matrices; det G=3, so the integral map V->V* has index 3. Modulo 3, G=[[2,2],[2,2]], rank 1 and radical F3*(1,2). This radical is exactly the original mod-3 hidden invariant line (V/3)^C3 from Portfolio90, though invariant-vector existence and Gram degeneracy are logically different properties. The original integral V^C3=0. Its positive-degree cyclic cohomology H^1(C3,V)=Z/3 is detected by Bockstein: for v=(1,2), (tau-1)v=(-3,-3); dividing by3 gives (-1,-1), which is not in im(tau-1) because its coordinate sum is -2 mod3.

Use the original quotient coordinate (q,h)=(x+y,x) mod3. Its actual source actions are tau(q,h)=(q,h-q) and sigma(q,h)=(-q,h). Original Gram reduces to G3((q,h),(r,j))=2qr, which is blind to h. Hence no nondegenerate scalar-valued S3-invariant Gram pairing is obtained by reducing the original integral Euclidean metric. Stronger: enumerate every 3^4=81 bilinear forms on V3, impose tau^T M tau=M and sigma^T M sigma=M. Exactly three survive: 0, the all-ones matrix, twice that matrix. All have determinant0; there is NO scalar-valued perfect S3-invariant bilinear pairing on the actual reduced two-dimensional representation. This is a complete finite classification, not a guess about positivity.

## 3. The actual charged remedy: determinant and original readback

Define omega((q,h),(r,j))=h*r-q*j in F3. In original x,y coordinates this is the determinant x*y'-y*x'. The original rotation preserves omega; original reflection negates it. Thus it is a perfect alternating pairing valued in the sign representation of S3, equivalently V3 ≅ V3* tensor sign. The scalar-invariant failure is repaired only after retaining the orientation charge. The classification of sign-covariant forms has exactly three members, 0, omega, -omega; the two nonzero forms have determinant1 mod3. This is not a positive pairing.

Two original probes reconstruct a vector exactly:
    omega((q,h),(1,0)) = h,
    omega((q,h),(0,1)) = -q,
    (q,h)=(-omega(v,(0,1)), omega(v,(1,0))).
The previously hidden invariant direction (q,h)=(0,1) is invisible to G3 but omega(v,(1,0))=1, so the observed information loss is now precisely diagnosed. The source module DASHI/Unified/CubicKummerChargedDualExact.agda imports original C3Phase and original CubicKummerIntegralResidualExact, proves by constructor exhaustion both covariance laws, the Gram radical and two-probe exact recovery; attached to Unified.Everything. No new abstract trit source or invented group action.

## 4. Constructed diagonal charge cancellation against actual cyclotomic dual pants

Portfolio92/95 original A_m=F3[w]/w^e (e=2*3^(m-1)) has perfect socle pairing s(a,b)=[w^(e-1)]ab. Its original inversion iota(w)=-w yields s(iota a,iota b)=-s(a,b), since e-1 is odd. This minus sign matches the reflection charge of the actual Kummer A2 reduced standard lattice.

On the explicitly CONSTRUCTED comparison tensor T_m=V3 tensor_F3 A_m, define
    B(v⊗a,u⊗b)=omega(v,u)*s(a,b),
extended bilinearly. B is perfect: tensor of two perfect finite pairings. It is alternating (omega alternating, s symmetric); it is invariant under tau acting on V3 and under the diagonal (sigma,iota) acting on V3⊗A_m, because the two reflection signs cancel. For a single Kummer reflection or a single cyclotomic inversion it changes sign. The diagonal action is a well-defined S3 action: tau^3=1, (sigma,iota)^2=1, (sigma,iota)tau(sigma,iota)=tau^-1.

Dual monomial basis is explicit: choose Kummer charged basis pairs ((1,0),(0,1)) and ((0,1),(1,0)) with values -1 and 1. Pair each w^j with w^(e-1-j), the original Portfolio95 reflected monomial address. Hence all 2e tensor coordinates are observable with exact sign-aware backward readback. This is a source-specific comparison representation. It is NOT a proof that T_m is a submodule of an actual global arithmetic cohomology group, an absolute shtuka, the FM complex, or a Wilson Hilbert space. A proposed arithmetic identification must still provide its original integral map, filtration, actions, nontrivial charge and chain-level compatibility.

## 5. BIDI: forward/requirements/backward and operational guards

Forward edge: the original S3 integral root lattice and the original Base369 binary-oriented pants cyclotomic tower. Shared requirement: preserve the actual index-3 root/weight discrepancy, hidden mod3 invariant, the Kummer sign character, and the cyclotomic inverted socle charge. Backward edge: omega's two source probes and Portfolio95's complemented monomial readback; only their explicitly constructed diagonal tensor cancels the two signs.

This negative-plus-constructive theorem prevents four false cross-pollinations:
1. The original Kummer integral Gram does not remain perfect at p3; reducing it cannot pay a backwards observer.
2. The cyclic C3-invariant perfect alternating form does not give a scalar-invariant S3 pairing; the transposition sign matters.
3. The characteristic-3 tensor is not the original characteristic-five syntomic cut. The sampled original-row comparisons and produced-boundary witness now pass on the concurrent scoped original FM gate, but bounded genuine marked convergence, full filtered comparison, original cutoff/derivative proof outside sampled rows and intrinsic degree remain unpaid.
4. The YM signed covariance and Hilbert positive spectral receiver cannot be replaced by this alternating F3 form; nor can PNP original exact-one compatible payments be inferred from a finite dual-basis reconstruction.

## 6. Tests and acceptance

Executed exact connector V8 checker scripts/check_portfolio96_charged_kummer.js:
- Kummer paired rotation/reflection/alternating tests: 243.
- Original Gram invariance plus hidden-coordinate readback/radical: 189.
- Complete scalar form classification: 3 invariant forms, all degenerate; 3 charged forms, two perfect.
- Diagonal tensor tests at e=2,6,18,54,162: 19,602.
- Constructed tensor dual-basis checks: 484.
- Integral Gram, alternating determinant and Bockstein assertions: 5.

Independent local SymPy checked integral tau^T G tau=G, sigma^T G sigma=G, tau^T J tau=J, sigma^T J sigma=-J, det G=3, mod3 radical and all 81 bilinear invariant matrices. No Agda kernel executable was present in the model's container; Agda is source-written only. No workstation native, CI, TeX render or independent field ramification check in this tranche. Concurrent original FM qualification was source-read, not rerun in this tranche; 270 sampled original-row checks passed there, but no general signed FM theorem or resource-complete marked certificate. All original sources, historical attribution, separate manuscript authority and existing completion flags unchanged.


## 7. Concurrent original FM acceptance reconciled, not promoted

[The concurrent original FM qualification](Portfolio95OriginalFMQualification20261215.md) at portfolio head 535e6a66 requalifies byte-matched original production slices: 270 original rows versus legacy transpose plus one positive original-boundary MEMBER, including direct/fallback and derivative source cases. Its actual unit-one M125/G25/h5 bounded marked round produced one row, 143 pending and UNKNOWN_RESOURCE; no certificate and no controlled speedup. The present Kummer/369 tensor is an independent characteristic-three algebraic theorem, not a new proof of the characteristic-five differential/PD transposes. This reconciliation preserves both source owners and prevents calling the actual production comparison unexecuted.
