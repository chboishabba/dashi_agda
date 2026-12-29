# Full non-Abelian 369 Fourier receiver — 12 December 2026

Johl Brown / DASHI, ChatGPT-assisted. Source base 9f1bbba7f0c11f1bff65991bdb8cb3855984398b. Preserve classical finite group Fourier (Serre, Terras, Stone–von Neumann), original #1148 regular-H4 intertwiner, #1098/#1162 Heisenberg action, #1576 extension-aware Fourier, and Paper 10 tensor butterfly owners. This is a downstream receiver, not a new group, a Monster representation identification, or a physical theorem.

## Actual source and mathematical weld

Reuse Monster3BFiniteHeisenbergCentralExtensionExact, Monster3BFiniteHeisenbergGroupLawFrontierExact, Monster3BFiniteSchrodingerHeisenbergActionExact, Base369AppraisalHeisenbergMonomialActionBidiExact, scripts/iit_jfine_h4_central_phase_fourier_intertwiner.py and scripts/toe_cyclotomic_butterfly.py.

Let X=F3^n, d=3^n and zeta^3=1, zeta != 1. Original cocycle convention:
(a,b,c)(A,B,C)=(a+A,b+B,c+C+b.A). The positive representation convention is W_s(a,b,c)e_x=zeta^(s(c+b.x))e_(x+a) (s=1,2); characters chi_(u,v)=zeta^(u.a+v.b). Direct substitution proves W_s(g)W_s(h)=W_s(gh). Define F(f)(rho)=sum_g f(g)rho(g); with convolution (f*g)(k)=sum_(uv=k) f(u)g(v), F(f*g)=F(f)F(g), in that order. This convention differs from a transform using rho(g)^* (which reverses the product under this convolution convention).

First take central FFT h_s(a,b)=sum_c f(a,b,c)zeta^(sc). For s=0 use the original full 2n-axis C3 tensor FFT, yielding d^2 scalar blocks. For s=1,2 let P_s(a,k)=sum_b h_s(a,b)zeta^(k.b). The full matrix block is B_s(y,x)=P_s(y-x,sx). The coordinate change (y,x)<->(a,k) is bijective, inverse x=s^-1 k, y=a+x. Thus inversion is ordinary inverse FFT on b, followed by inverse centre FFT; s=0 uses inverse FFT over a,b. No dense representation table or arbitrary selected normalizer is required.

Over C, the clock and shift generators act irreducibly: diagonal clocks separate every x and translations are transitive on their one-dimensional joint eigenspaces. Distinct s give distinct central characters. Dimension-square equality d^2+2d^2=|H_n| proves completeness. The explicit inverse independently establishes group-algebra coordinate completeness over F7, where the group order is invertible and the primitive cube root is 2. For complex coefficients, Parseval is sum_g |f(g)|^2=(sum_(u,v)|F0(u,v)|^2+d sum_(s=1,2)||B_s||_F^2)/(3d^2). For real inputs B_2=conj(B_1), F0(-u,-v)=conj(F0(u,v)); no claim of real conjugation within the split F7 arithmetic. For a single existing Schrödinger state, apply the actual selected W_s actor; do not unnecessarily materialize a full group function.

The transform has (1+4n/3)d^2 radix-three butterflies: d^2 central, 2n*d^2/3 scalar-sector, and n*d^2/3 each nonzero central sector. At n=6: 4,782,969 butterflies, exactly 1,594,323 coefficients, 531,441 scalar blocks plus two 729x729 blocks. Arithmetic O(|H_n| log |H_n|); address formation costs and all memory movement must also be charged. General convolution additionally requires two dense d x d matrix products; no O(N log N) general convolution or GPU speedup asserted. A sparse sum of original monomial operators can instead be applied directly to a state, subject to measured support cost.

## Executed checks and source boundary

- cb3a5291: actual independently executed JS finite-field oracle, all 729 rank-one ordered delta products, 432 noncommuting ordered pairs with identical Abelian quotient products, 270 dense direct representation-sum coefficient comparisons at n=1,2, exact round trips at n=1,2,3,6 (largest 1,594,323 coefficients), ordered convolution at n=1,2,3. Rank 3 uses sparse second input. All passed. No native run.
- be0f2649: Python receiver imports the actual existing butterfly, rather than writing a second production tensor FFT. Local source reproduction with original extracted root/butterfly bodies passed cyclotomic round trips 27,243,2187. Receiver source length 2260, codepoint sum 177883 matched authored commit content. Not a complete repository checkout or cryptographic exact-blob verification.
- No Agda kernel, full native Rust, SPIR-V, GPU or CI run. No performance claim.

## Next controlling gates (one receiver, not duplicate architecture)

1. Formalize the factorization, inverse and ordered product on the existing Heisenberg group and finite cyclotomic sum owners; reuse the proved group law and arbitrary Schrödinger action, existing #1148 orthogonality, and original ternary Fourier inverse. No replacement carrier. Kernel acceptance remains open.
2. Consume this plan in the existing dashiCORE Rust/SPIR-V compiler (#5): center butterfly -> split scalar/full tensor and two partial tensor transforms -> exact digitwise gathers. Fuse final reindex and phase-sector handling where profitable; compare explicit strides, bytes, setup, and actual matrix/monomial consumer costs. Add inverse and rejection tests.
3. Preserve central character and original operator identity across coarse/fine changes; projection to s=0 destroys noncommuting information. Retain s=1,2 for consumers that need it. Physical neutral Yang–Mills sector is NOT identified with s=0; a source-owned intertwiner to original Wilson dynamics and actual attenuation estimates remain separate.
4. Compare the real source operators and GPU performance only after the existing GFX803 admission/retirement and compilation gates. Keep conventional FFT, structured operator and exact convolution performance separate.
