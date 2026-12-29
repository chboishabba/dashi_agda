# Portfolio95 — original 369 dual pants geometry and perfect arithmetic residual readback

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry f23b00577824a0d82772339aba09e628bb48a81d. Extend [Portfolio92](Portfolio92PantsFrobeniusParity20261215.md), [Portfolio93](Portfolio93PersistentPhasePackets20261215.md) and [Portfolio94](Portfolio94DirectTerminalPacket20261215.md). Original Base369CyclotomicPantsRefinementExact blob abff518d6f603343206d667ed775545d83021776; Base369BinaryTernaryRefinement 6345afd94fda8b8b5a45f635bf3fba6486c1998d; TernaryPantsFrontierExact c61abc764e9a1b17f7f7567b960e28f37a56c695; original puncture a291bec4db3e8de82543e3adf699fc7ddde4a213. Classical truncated polynomial Frobenius algebras/socle pairing, radix expansion and adjoints retain credit; no novelty claim for classical duality. New specialization: actual signed 369 pants complement, dual coefficient receiver and exact Frobenius defect support on the same arithmetic coordinate as pass92. Preserve pass93/94 original FM and JMD attribution; not an FM/AP199 solution.

## 1. Recover already implemented forward edge

Pass92 has the requested oriented address and exact append/split receiver, not just sector counts. At depth m-1, monomial index j uses initial 0/1 orientation then original digits 3,6,9 as 0,1,2. Appending k zero digits gives j -> qj, q=3^k. Original sign-compatible coordinate w=(z-z^-1)/2 has leading term t, F(w)=w^3, inversion w->-w. Put A=F3[w]/w^e, B=F3[W]/W^(qe), e=2*3^(m-1), i(w)=W^q. The actual decomposition B=sum W^r i(A), 0<=r<q, and R_r coefficient extraction are pass92. Pass93 has exact 5-node moment/residual persistence over Z/5^N; pass94 direct terminal packet sink is source-written on original FM and standalone-tested but original full integration remains unexecuted. Do not substitute characteristic-3 pairing for those original modulus-5 consumers.

## 2. Dual address is existing orientation flip and digit complement

On a depth n oriented address, flip negative/positive and exchange digit3/digit9 while fixing digit6. In the big-endian monomial chart this sends j to e-1-j, e=2*3^n: initial orientation a -> 1-a, every digit d -> 2-d. The complement is involutive, commutes with append when the appended digit is also complemented, and on q-blocks sends (a,r) to (e-1-a,q-1-r). Thus zero-suffix refinement has dual all-two suffix, not another zero-suffix. This is a monomial dual address, not a cyclic antipode or the primitive residue unit inversion; inversion of the arithmetic coordinate acts instead by (-1)^j. Existing original 369 resolution and pants topology remain authoritative.

## 3. Actual perfect pairing and BIDI dual reopening

Define lambda_A(x)=[w^(e-1)]x and lambda_B(x)=[W^(qe-1)]x. Pair x,y by lambda(xy). Both symmetric pairings over F3 are perfect: monomial matrix anti-diagonal 1. As e and qe are even, inversion sends lambda to -lambda; even and odd spaces are totally isotropic individually and pair perfectly with one another. This is an algebraic bilinear form, not a positive Hilbert norm.

Write x=sum_r W^r i(x_r), y=sum_s W^s i(y_s). Only r+s=q-1 can hit the top coefficient, since r+s<=2q-2. Hence
    <x,y>_B = sum_r <x_r,y_(q-1-r)>_A.
For I_r(a)=W^r i(a), adjoint I_r^*=R_(q-1-r). In particular original inclusion i^*=R_(q-1), whereas R_0^*=I_(q-1). The optimal retraction R_0 is dual to the shifted inclusion, not to i itself. Pairing two retained I_0 branches always gives zero for q>1. This is an exact original-geometry warning against using an unshifted backward receiver. To recover x_r, pair x with I_(q-1-r)(w^(e-1-j)) to read its j-th coefficient. These tests are an independent complete dual basis; no fewer than qe independent scalar linear observations can recover arbitrary B. The number of observations is not a runtime lower bound for structured inputs.

## 4. Actual Frobenius defect and its backward support

For F_A^k, its adjoint sends w^l to w^(e-1-(e-1-l)/q) if q divides e-1-l, otherwise zero. This follows directly from <w^(qj),w^l>=1 iff qj+l=e-1. It has rank ceil(e/q), supported on the reflected retained index set. For D=R_0 F_B^k - F_A^k R_0 from B to A, pass92 gives D(W^j)=w^j if j<e and q does not divide j, otherwise 0. Its adjoint is
    D^*(w^l)=W^(qe-e+l) if q does not divide e-1-l, otherwise 0.
This follows by pairing the unique j=e-1-l column with its fine complement. Thus both directions have rank e-ceil(e/q), and exact dual support is the reflected missing branch, with no search. This covers also k>=m (partial final q-block), where replacing ceil by e/q is invalid. No nondegenerate pairing on the retained image alone, no universal norm, physical attenuation or global arithmetic-base claim.

## 5. Cross-paper receiver and limits

Forward original pants append -> actual arithmetic inclusion and packet coefficients. Shared requirements: source pairing, reflected branch r -> q-1-r, retained chart identity. Backward original dual coefficient -> shifted inclusion and all residual directions -> exact reconstruction. This gives a stronger source-specific model of the BIDI principle: a backward observer must be an actual dual of the forward map, not an identically labelled branch. For PNP, original exact-one witness/refusal and chart proof replay remain mandatory; this is not polynomial acquisition. For YM, NS and GR a physical positive pairing and original scale estimates remain separate; the algebraic socle form is not that norm. Pass94 arithmetic direct terminal integration, AP199, filtered comparison, independent degree, original physical gap and C1 remain open.

## 6. Exact reference

Executed connector V8: {"depthPairs":15,"addressChecks":9438,"dualBasisChecks":88572,"packetPairings":2340,"defectAdjointChecks":180,"negativeControls":30}. Exhaustive finite address complement and monomial adjoint checks, deterministic full-vector packet pairings and defect-adjoint checks, explicit same-branch pairing failure. Source extension uses existing digit and orientation types, no new carrier. No Agda kernel, CI, native workstation or TeX compilation. 
