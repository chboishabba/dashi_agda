# Zeta commuting square and retained relational packets

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1597 52e81fb9de839c1767e697b58abf8f65dfd57c0e. User directed the original zeta commuting square [zeta,zeta squared,zero OR one]. Inspected original owners at f4b255062771b4d1200771167323f54097aa6bae: X369TernarySupportOrientationConsumerExact (a2b109160e7209433426660ececcbf99b5c31981, phaseTraceSquare and phaseConjugation), Monster3BZeroZetaSquaredC3SeparationExact (3aca8b05fc9f569efc9be689a07ce5bdae1166d4), RHGRHIndexedZeroZetaPhaseResidualWeldExact (0ee6ef8452e6a8b9a1d14b118cd9584c2d5fe0c0), C3FourierConjugationExact (5c53fa45094203b02cb7183d150bc737cda9c8e3), ZetaIrrationalFibreCommutingSquareBidiExact (d7da930fd05a3457b4b0968035ca4f448a3400f5), C3CyclotomicAmplitudeAlgebraExact (d06b9d50c9d7ea83c17ef023d098f7c98e43f881), Monster3BCyclotomicLinearAlgebraExact (9b9e0e4d63ebc3a5fb25414ddc305571905ca273), Monster3BBalancedRegularFibreExact (599ad5191901ccc5056a6621270b80ef39ced28e), BalancedTernaryC2C3DihedralCodecBridgeExact (ae1704bb5e880c46c97f1e2db3566fcf020087f6), X369OriginalTorusCharacterOrthogonalityExact (52b93364145b52385dc9a9a678370b18e6338c98), X369OriginalTorusSpectralBasisExact (55686cc9e9a71449768157b210c66878dce9bcb7). Reuse retained packet and GeneratedRelationalCompletionExact; preserve all its original cultural and philosophical provenance. Classical sources as inherited: Washington, Introduction to Cyclotomic Fields, 2nd ed. (1997), DOI 10.1007/978-1-4612-1934-7; Terras, Fourier Analysis on Finite Groups and Applications (1999), DOI 10.1017/CBO9780511626265; Serre, Linear Representations of Finite Groups (1977), DOI 10.1007/978-1-4684-9458-7; Barraclough and Wilson, DOI 10.1112/S1461157000001352, for scoped original Monster source. Classical finite Fourier inversion and coset orthogonality applied to compound/relational packets, not claimed new Fourier theory.

## ZP1. Action-dependent completion

Actual phaseLabel maps SSP negative to zeta², positive to zeta, zero to scalar 0. Original phaseTraceSquare gives common trace -1 for both nonzero orientations. Actual multiplicative C3 phase group instead contains 1 (exponent zero), zeta, zeta². Do NOT identify scalar zero with unity or assert that SSP cyclic successor is scalar multiplication by zeta on these labels (SSP zero moves, scalar zero cannot). Reflection on unit phases gives orbits {1}, {zeta,zeta²}; the latter is minimal among supports containing either opposed phase, sum -1, product 1. Phase advance by zeta gives unique minimal nonempty support on unit phases {1,zeta,zeta²}, sum 0, product 1. On original tagged four-mode carrier extend advance by fixing scalar zero: this adds a distinct singleton orbit, not a replacement of nonzero compound. Reflection has three orbits (7 nonempty invariant supports), advance has two (3 nonempty supports), simultaneous action also has two. New Agda source imports actual C3Phase, phaseTraceSquare, CoherentPacket and gives full phase packet/no atomic selector and pair closure under reflection/failure of advance. No change to original SSP semantics. Compound existence is relative to an admitted source grammar, not a proof of original atomic inhabitation.

## ZP2. Exact reconstruction of multiplicities

For counts (x,y,z,w) of (1,zeta,zeta²,literal scalar zero), n=x+y+z and A=a+b*zeta=x+y*zeta+z*zeta² give a=x-z, b=y-z. Inverse:

    x=(n+2a-b)/3; y=(n-a+2b)/3; z=(n-a-b)/3; w=w.

Require nonnegative integral recovered counts on the multiplicity carrier. If total count is used subtract w first. A alone has precisely the diagonal ambiguity (x,y,z)→(x+t,y+t,z+t) and invisible w. DC resolves regular-cycle ambiguity; w resolves scalar-zero multiplicity. Conjugation swaps y,z, fixes x,w and sends A→conjugate A. Advance rotates (x,y,z)→(z,x,y) and sends A→zeta A. Thus full signature is separating and equivariant; trace is a coarse invariant only under conjugation. New packetTraceSquare consumes existing StageCommutingSquare; denominator-free inverse identities source-written using original rational solver. This reconstructs counts, not arbitrary hidden identities or correlations. Existing Monster regular-fibre owner already gives 65610 complete cycles (196830 states) plus 53 residual in W of dimension 196883, not rediscovered here.

## ZP3. Relational packets rather than product of marginals

Use exponents in F3. Diagonal translations (x,y)→(x+t,y+t) have three minimal packets D_r={(x,y): y-x=r}. Their single-coordinate marginals are identical. Reflection sends D_r→D_-r. With unnormalised F_R(k)=sum_(x in R) zeta^(k dot x),

    F_Dr(k,l)=3*zeta^(l*r) if k+l=0, else 0.

Substitute y=x+r and use three-root cancellation. Mixed character (-1,1) recovers relative phase r. Independent rotations, unlike common rotation, act transitively on the whole nine-site space.

In three coordinates H={h: h1+h2+h3=0}; its three cosets C_r={x: x1+x2+x3=r} are minimal nine-site packets. Every pair projection is a bijection onto F3², since the omitted coordinate is uniquely determined by r and the two coordinates. ALL pair marginal multiplicities agree for the three distinct relations. Yet

    F_Cr(k)=9*zeta^(t*r) if k=(t,t,t), else 0.

Substitute x3=r-x1-x2; the two independent finite sums vanish unless k1=k3=k2. Mixed mode (1,1,1) recovers the independent face r. New Agda source uses actual phase constructors and multiplication for all three pair-extension proofs and a concrete face inequality. This is not an identity with arbitrary native trialectic face. Actual GeneratedRelationalCompletionExact.NativeEncounter still requires its admitted rule and full pants InterfaceMatch, not a new phase label substituted for the seam.

## ZP4. Quotient spectral decoder

For any subgroup H≤F3^d, invariant relations are exactly unions of H-cosets. Their Fourier coefficients vanish outside H^perp: translating by h multiplies the character sum by zeta^(k dot h), so nontrivial character on H forces zero. For k in H^perp, F_R(k)=|H| sum_(x+H in R/H) zeta^(k dot x). For any x, sum_k F_R(k) zeta^(-k dot x)=3^d*1_R(x), by factoring the orthogonal character sum coordinatewise. Thus annihilator modes alone reconstruct every H-invariant relation, with other modes known zero. General relation requires full transform; real weights admit conjugate pairs and DC. This is finite exact algebra, not a generic cheap algorithm for implicitly represented relations. Source action, higher-order correlations, and domain evidence must be retained.

## Verification

Local scripts/check_zeta_retained_packet.py executed within timeout 90s: 16 tagged supports, 6561 multiplicity vectors, all 512 two-coordinate relations and 4608 exact inverse coordinates, 3 diagonal and 3 face cosets with all pair marginals and mixed spectra, 8 invariant coset unions. Initial congruence assertion sign was corrected to (n-a-b)%3==0 before successful replay. Executed Git blob 0d4dde750265ea552eed690ed8d01c8afc259ce6. Integer-pair checker implements original cyclotomic laws independently, not kernel execution. New DASHI/Reasoning/ZetaRetainedPacketExact.agda source-written; Agda absent on PATH. General quotient decoder given analytically, not fully formalized. No manual CI, merge/master mutation, RH/analytic zeta/Monster new source selection or Clay promotion. Native/pants admission and kernel verification remain.
