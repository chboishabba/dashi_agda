# DASHI extension-aware Fourier P0 (2026-12-05)

Base master 57e509d29202b85cbea10964911bd100fa818d81. Original target: competitive full arbitrary-length FFT in dashiCORE/SPIR-V, and independent end-to-end spectral and exact integer multiplication acceptance. No measured speedup, no CI or kernel claim.

## Owners and scope

Reuse DASHI/Algebra/TriadicFiniteArithmetic.agda and TriadicDepthOneCharacters.agda; DASHI/Analysis/NonArchimedeanOddCharacterDFTSourceReuseExact.agda; DASHI/Physics/Closure/NSTriadKNLuoFiniteFourierInversionFromResolutionExact.agda; scripts/toe_cyclotomic_butterfly.py and toe_cyclotomic_hom_batch.py; scripts/check_hyperfabric_9d_source_walk_signed_corner_fourier_20261123.py; scripts/check_monster27_voa_cube_full_spectral_chart.py; Paper 10 sections 8–10. Original work: classical finite abelian character theory, Cooley–Tukey (1965), Good (1958)/Thomas, Rader (1968), Bluestein (1970), Rabiner–Schafer–Rader chirp-Z (1969). No novelty claim for these identities. PRs #1466, #1407, #1546, #1545 are separate donors, not dependencies. Source review of those PR metadata is not full branch audit.

## Mathematical source: extension and conductor

For a finite abelian exact sequence H -> G -> Q, choose a section s and write g=s(a)+b. The cocycle kappa(a,c)=s(a)+s(c)-s(a+c) is in H. For any character eta of H, extend eta to G (finite abelian characters extend into the complex circle). Set t_eta(a)=eta_tilde(s(a)). Then t_eta(a)t_eta(c)=eta(kappa(a,c))t_eta(a+c). All characters of G are uniquely chi∘projection times eta_tilde, by restriction and quotient descent. Substituting in the character sum proves F_G = F_Q after diagonal conjugate(t_eta) after F_H, with explicit indexing. Inverse reverses the steps, divides by |G| for unnormalized Fourier. A section change s'=s+u shifts b'=b-u and t'=t eta(u), so the phase product is invariant. Over finite fields require the relevant exact-order roots and invertible carrier size; do not infer general extension of field-valued characters without checking.

Cyclic receiver: N=pm, x=a+mb, k=pk'+r. Then z^(kx)= (z^m)^(rb) z^(ra) (z^p)^(k'a). This gives the explicit selected-fibre recursion, including r=0 coarse branch. In coprime CRT coordinates x=a e_m+b e_n, e_m=n inv(n,m), e_n=m inv(m,n), e_m e_n=0 modulo N and e_i^2=e_i. Factor the kernel with local roots z^e_m and z^e_n. Both input/output addresses use the CRT idempotents.

For N=p^d and E_r the conditional average on residue modulo p^r, a character k is fixed by E_r iff p^(d-r) divides k; otherwise its fibre sum is zero by the geometric series. Thus F E_r F^-1 is the exact low-conductor mask, F(E_r-E_(r-1))F^-1 the exact detail mask. This proves equality of subspaces, not equality of every basis, physical Laplacian, or Monster representation. Wave evolution must transport the original operator by conjugation. Arbitrary sparse selections need explicit consumer dependency; no blanket sublinear FFT claim.

Rader: for prime length p and generator g, map input a_j=x_(g^-j) and kernel b_j=z^(g^j). Their cyclic convolution gives output at g^k after adding x_0. Chirp-Z: W=w^2, a_j=x_j A^-j w^(j^2), b_l=w^(-l^2), output w^(k^2)(a*b)_k. Embed l=1-N,...,M-1 modulo L>=N+M-1, so no alias in the requested outputs. Bluestein is the A=1, W=primitive-N-root instance. Existing Paper 10 quadratic chirps are tensor-field donors, not the same arbitrary cyclic instance.

## Executable tranche

scripts/dashi_extension_fourier_reference.py is a finite-prime-field reference. It implements arbitrary mixed-radix recursion, selected fibres, C3 modular leaf, CRT, Rader, chirp-Z and conductor masks. Tests use independent dense DFT and fail-closed invalid cases. Prime leaves use direct DFT unless an explicit alternate algorithm is selected. This is deliberately not a second production tensor implementation: the existing Paper 10 butterfly is the tensor owner. Its exact cyclotomic-to-modular instance must be compared directly in the next test. No exact-head test receipt yet.

## Controlling ledger

| Package | Current source | Remaining decisive payment |
|---|---|---|
| G1 extension | Written character, rechart, conductor and CRT derivations; exact reference | Generic Agda proofs instantiated from existing owners; exact-head acceptance |
| G2 scalar | Modular root checks; prior Eisenstein owner | Recursive cyclotomic root address lowering; FP32/FP64 error and phase recurrence, NTT modulus/CRT/carry bounds |
| G3 operator | Reference cyclic/CRT/Rader/CZT, selected branches | Actual donor parity, optimized plan DAG and costed prime fallback; real/antipodal and multidimensional transforms; original NS dealiased convolution, wave operator and enriched Monster carrier transports |
| G4 native | Prior dashiCORE and fastest-pi donor references | Inspect native integration, Rust/SPIR-V implementation, resident buffers, wave64/occupancy/LDS plans |
| G5 acceptance | Independent dense comparator source | Same output/order/precision as VkFFT; separately report full FFT, structured consumers, setup, traffic, GPU timing and end-to-end pi throughput with exact products |

Proof leads development leads local run. Never treat a source-written receipt or finite test as general proof. Never identify C_(3^d), C3^d, open cube, physical Fourier lattice or Monster module by cardinality. No GPU execution or physical promotion in this tranche.

## Hierarchical receiver and direct spectral rechart

On each level store the local nonzero character channels h_r(a), r=1,...,p-1, and recurse on h_0. The coefficient count is 1+sum_(j=1)^d (p-1)p^(j-1)=p^d. Local inverse Fourier over r recovers the original fibre after coarse recursion. With the unnormalized convention, this is a complete localized character-detail basis, not a unitary Haar normalization. In digit-reversed dual indexing the tensor transform uses exactly the same branches but omits the cyclic phase D_r(a)=z^(ra). Direct hierarchy-to-spectrum compilation transforms h_r by F_m D_r for cyclic, by the tensor F_m for split. Coarse r=0 recurses in either case.

Consequently the tensor-to-cyclic basis change is block diagonal in the first fibre-character index: B_0 recurses and B_r=F_m^cyclic D_r (F_m^tensor)^-1 for nonzero r. The explicit receiver does not reconstruct a full spatial array. General rechart may cost as much as multiple transforms; no speedup inferred. Original operators must be conjugated, not replaced by native operators of the receiving geometry.

Fresh independent local Python/SymPy modular reproduction (not exact committed bytes): 66 mixed-radix/inverse/selected/CRT, 25 conductor/detail, 6 Rader, 6 chirp-Z checks PASS, total 103. No invalid-case, hierarchy, Agda or GPU execution covered by that receipt. New hierarchy source and fixtures remain unexecuted until independently checked.

Second independent local exact-arithmetic reproduction: 27 hierarchy reconstruction, cyclic/tensor spectrum, direct tensor-to-cyclic rechart and inequivalence checks PASS across p=2,3,5, using independent dense DFT in the rechart receiver. Combined independent evidence 130 comparisons. This is not an exact committed-byte run. Added explicit A=1 Bluestein fixture and a mandatory original Paper 10 butterfly parity test (Eisenstein-to-field evaluation and digit reversal), source-written only. No Agda kernel acceptance, SPIR-V compilation, or actual RX580 result. Do not promote native performance.

## 5·2, ramified Eisenstein and source-marked operator cut (2026-12-05)

Active receiver #1576; donors audited by PR metadata #1570 (oriented Weil pairing), #1260 (actual lambda^9 quotient), #1291 (pants), #1407 (signed convolution), #1148 (Heisenberg Fourier), #1250 (Monster action), #1244 (braid commutators). Master source bodies read: HalfChartNineRingQuotientExact, EisensteinNineRingInterferenceExact, EisensteinC3FourierExact, CoarseFineRelativeFibreExact, Monster196884FibreInterferenceExact, Base369SharedNonaryIdentityTransportExact, R2P227729AntipodalThirteenFiveOrbitFourierCutExact, native C3/D4 checker. PR metadata is not complete donor-head proof review.

Ramification: lambda=1-omega, lambda^2=-3 omega. Even depth 2k gives additive C_(3^k)^2. Odd depth 2k+1 scales the index-three ideal lambda R by 3^k (unit factors do not change ideal); Smith factors 3^k and 3^(k+1). Thus depth9 is C81 x C243, neither C19683 nor C3^9. This identifies the additive DFT product but not the multiplication law or specific lambda-adic digit chart. Reuse #1260 actual carry and #1570 oriented pairing before claiming source-native ramified transform.

New Agda OrientedFourierSeamReopeningExact instantiates existing CoarseFineReopening on the actual HalfChart quotient. Receipt only changes at r0. On linear amplitudes the quotient incidence sends d0,r0 to the same basis element; retaining difference r=d0-r0 gives inverse d0=(s+r)/2, r0=(s-r)/2. Its unnormalized sum/difference block preserves the weighted norm (|s|^2+|r|^2)/2, not the ordinary norm on both coordinates. For actual pointed bulk this is a separate chart; its marker-to-half-chart bijection and action semantics still require payment. Fourier DC is not spatial seam.

New exact reference scripts/dashi_oriented_spectral_receiver.py consumes existing marker codec and PR1576 FFT. Source-written tests: all 10 seam basis states, explicit invisible residual, exhaustive original 196830 fine index/phase laws and 54 fixed states, full 196884 marker Fourier roundtrip and generator conjugacy, mixed C3 x C9 dense parity, hierarchy/tensor/cyclic parity. The chosen marked-site C3 actor is diagonalized by 65610 local butterflies, with 54 fixed channels, not a full arbitrary-length FFT. For original D4 on the fine carrier, source commute means it permutes regular block labels without changing the phase, hence phase transform intertwines that action. Coarse D4 action unselected. No physical coupling inferred from 54 equality.

Reverse solve remaining cut:
- G1: generic character extension kernel proof, source lambda digit <-> Smith index and dual pairing transport, exact original donor parity. Distinguish split, cyclic, ramified ring and filtration.
- G2: scalar Eisenstein/Cyclotomic lowering and precision bounds, normalized parity plus retained seam weighted metric, exact NTT carry/CRT bounds.
- G3: actual fine/coarse incidence or operator K from situated/relative-fibre/pants source, not a chosen arbitrary coupling. For a specified L, use conjugation F L F^-1; for quotient P, closure iff P L kills ker P. Reverse solve by retaining residual if closure fails. Braid: consume actual TextileNFibreCalculusExact crossings and #1244 nonabelian residual; verify Yang-Baxter and inverses for selected representation, compute Fourier conjugates and pure commutator observability. Permutation shadow alone cannot identify Borromean invariant. Monster same-source product/action not required for ordinary FFT, separate enriched-consumer acceptance.
- G4: inspect original Paper10/native plan ABI, compile common plan DAG to Rust/SPIR-V with phase/axis/fibre specialization, full/selected output, mixed and prime fallback, resident buffers; no second generic tensor engine.
- G5: committed-byte local tests and kernels; compare VkFFT same operator/order/precision and matched GPU timing; exact integer multiplication and fastest-pi end-to-end receipts. No CI, no speed claim. Current new source not executed or kernel checked.
