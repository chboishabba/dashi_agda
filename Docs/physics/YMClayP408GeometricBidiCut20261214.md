# TG139 — geometric bidi cut: physical dual recovery on one of two visible channels

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 c504ff1bea5b655206bab0b8de28ed638bfda10e, 727 commits, mergeable on recheck. User directs forward edge <-> requirements <-> backward edge per existing bidi formalism. Reuse [original reverse-solve](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md), [BA1–94](YMClayP408FullSpatialBidi20261210.md), [BC5/TG68](YMClayP408RetainedBridgeAmplification20261210.md), [TG116 WT1–11](YMClayP408WeightedBC5Transport20261214.md), [TG138 PS1–12](YMClayP408PinnedSlab20261214.md), [TG137 antipodal selection](YMClayP408AntipodalLoopScore20261214.md), original JMD antipodal-five metric frame and directional residual owners. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. Classical spectral theorem, conditional expectation contractions and quaternion polarization retain ordinary attribution. New deduction is the visible two-channel frame and its composition with the existing bounded physical dual test, not a new gap theorem. Preserve JMD, reviewed donor and meta-introspector provenance.

## GB1. Backward edge: the actual soft witness

Use the original SY2 positive reference measure A_* with both periodic orientations and the actual fixed physical increment b. D_j=int (1+y^J)y^j dA_*, E_j=int (1+y^J)y^j (1-y)^2/y dA_*. For fixed 0<v<r<1 the existing backward bound is E_j <= (1-v)^2/v D_j+2v^(j-1)F_*, F_*=int dA_*. A positive admitted spectral witness in [r,s] with s<1 gives D_j>=c_w r^j after the fixed-p mesh limit on the selected late subsequence; the subexponential reference cap pays the second term relative to D_j. Thus for any proposed common delta_G>0 it suffices to exclude such witnesses sufficiently close to one. No assumption of a single word with E/D tending to zero for all p, no changing the order of limits, no discarding high-high pairs.

## GB2. Forward edge: exact positive two-channel cover

Use TG68's original bridge and endpoint law pi, with f=f_V=E[V|raw cuts], D=||f||²=D_j. The other slot f_U has norm squared E_j. Let T_t be the actual conditional observation map from raw cut functions to noisy cut functions. Both use the same law. Use PS7's K_redraw=P_S*P_S, a positive self-adjoint contraction, with the conditional S and actual independent original redraw; not the physical transfer. At s=r_slab² log(beta)/beta, let P=1_[1-eta,1](K_redraw) with eta=(log beta)^(-1/2). PS7 yields

    ||T_s (I-P)||² <= C r_slab²/(eta beta s) =: eps²=o(1).

This operator estimate follows by spectral projection of the PS7 dual bound and applies to the same underlying gauge-invariant cut channel (or its orbit-averaged version as in PS4). No commutation of T_s, P or physical transfer.

Define B0=I-T_s* T_s, B1=P T_s* T_s P on the endpoint prediction Hilbert space. Both are positive contractions, and exactly

    <f,B0 f> = D-N_V(s)=2 int_0^s J_V(t) dt,
    <f,B1 f> = ||T_s P f||²,
    |<f,(B0+B1-I)f>| <= 2 eps D.                 (GB1)

The error follows from the difference of squared norms of T_s f and T_s P f and contraction. Thus at least one of these actual two energies is >=(1/2-eps)D. With HJ6, the near-zero end in B0 is already o(D) through t_low; the remaining low interval is [t_low,s]. B1 captures the retained two-pin/sparse-exception sector, with four/six-loop observables on the later ranges as in PS9. The full operator cover avoids the need to compare each loop, prefix, spatial momentum or time interval separately. Neither B0 nor B1 is assumed a function of physical K, or individually uniformly bounded below. If E_j/D is small, all corresponding U observation energies are small simply by contraction. That fact supplies no contradiction by itself.

## GB3. Requirements: use the existing physical dual, not a new auxiliary gap

Use the actual positive transfer K and padded first contrast X=K^(u+b/2)(H K^b-K^b H)K^(v+b/2)/sqrt(Z), with actual mark H and orientations. Write LZ=K^b Z, RZ=Z K^b on Hilbert–Schmidt kernels. They are commuting positive bounded operators. On the positive joint spectral support set C=(L-R)/(L+R), bounded self-adjoint, zero at joint zero. With positive pads the original normalized second contrast has squared norm E_j and TG116 gives

    Q_phys=||C X||²/D,    E_j/D >= 4 Q_phys/(1-Q_phys).
    <X,(L-R)z>=<C X,(L+R)z>                     (GB2)

for admissible HS test z. No division by a small eigenvalue sum or literal inverse is required in this identity.

On the bridge with width-inclusive length L_bridge, W:X->sqrt(Z) X(x,y)/K^(L_bridge)(x,y) is the kernel-to-endpoint isometry into L²(pi), with the original strictly positive bridge kernel. Use the actual conjugate/H* orientation as appropriate (direct sum if required); f=W X. Pull B_i back by W*, Bhat_i=W* B_i W. Equivalently use their quadratic forms on the HS image. Both retain GB1.

One sufficient witness-only geometric certificate is: for the channel i carrying >=(1/2-eps)D, construct a test z_i on the SAME physical carrier such that

    Re <X,(L-R) z_i> >= c D,
    ||(L+R) z_i|| <= M sqrt(D),                  (GB3)

with c,M positive and common within G on the admitted ordered calendar. Equivalently for a concrete construction one may match the channel vector Bhat_i X by (L-R)z_i up to norm <=rho sqrt(D), with rho<1/2-eps, and retain the cost bound. The full vector match is stronger and optional: only its pairing against X is necessary. More generally use a sum of two test pairings with total cost bounded; no need to force both separate signs. From GB2, Q_phys >= (c/M)^2 and E_j >= 4(c/M)^2 D (or the sharper Jensen bound). This contradicts GB1's backward spectral witness for v sufficiently close to one. Conversely on any fixed positive-transfer carrier with ||C X||>=k sqrt(D), the abstract dual certificate follows by approximating C X by elements of range(L+R), since C X lies in the orthogonal complement of the joint kernel. Taking (L+R)z approximately C X gives a nonzero pairing and bounded denominator. That converse is nonconstructive with respect to locality: it does not supply a geometry-based test or uniform cost of forming z, nor prove the physical margin. Do not solve by inverting (L-R) near its small spectrum; the bounded denominator would then fail on precisely the backward witness.

## GB4. Geometric candidates and exact remaining proof cut

For B1, use PS1's two-ended bridge derivative of loop marks: D_left b[h]=beta Cov(h_loop,W_1 dot h | A), D_right b[h]=beta Cov(h_loop,W_(2r_slab-1) dot h | A). The retained conditional response must be transported to the literal physical left/right shifts of GB3, with both pads, gauge frame, closing arc and posterior subtraction intact. A derivative in a pin is NOT itself L-R. The missing estimate is the bounded-cost signed pairing against the selected X. Reuse PS7's redraw overlap, BA30–32 actual chart estimates, P.24/P.93 original refresh and shared circulation where their scope applies. For B0, transport the actual short-heat response [t_low,s] to the same physical dual, or prove it o(D) on the hypothetical slow witness so B1 suffices. The slab width a*r_slab tends to zero; iterating its auxiliary redraw does not produce a fixed physical cell. Need an actual coupled spatial-temporal transport, not a local inverse count.

The adjacent-square six-loop geometry from TG137 has an exact quaternion readout: orient based plaquette holonomies p=(p0,pvec), q=(q0,qvec) so that gluing cancels their common edge and the exterior loop is pq up to conjugacy. Then h_6=2 Re(pq)=h_P h_Q/2-2 pvec dot qvec. Relative dot is the opposed-probe polarization (||pvec+qvec||²-||pvec-qvec||²)/4, invariant under common root conjugation. Thus the actual conditional covariance of h_6 has product and transported relative-angle parts, both retained; no independence or sign of either. This is the existing antipodal quadratic consumer pattern, not identification of the two gauges or a physical gap from noncommutativity. Use it to select a signed local test, but its conditional response must still satisfy GB3 after physical transport. TG68's actual regular midpoint zeroes, Maxwell p^-10 and the positive two-state soft control defeat any proposed universal pointwise or purely auxiliary certificate. A single nonzero loop or commutator is not a uniform relative lower bound.

## GB5. Remaining lemma accounting

Selected L5 has ONE unproved dynamical payment: common witness-relative physical attenuation or alternate direct Q/soft-forward route. On this bidi realization the work packages are (i) actual same-source admitted U,V and GB1 visibility, supplied on stated defining SU2/padding/ordered calendar; (ii) geometric production of GB3 on the surviving visible response, OPEN (or direct physical exclusion of that witness); (iii) transfer of the common constants to each admitted compact simple G and literal calibrated fixed-smear family, OPEN beyond supplied scope. The split is a sufficient design, not independent compulsory B0/B1 gap gates. If low response is negligible do not solve it; if not, a direct B0 certificate suffices. All group/source A0.1, A0.2/C1, TG94 B1/B3 scoped adapters, G1 and independent/kernel acceptance remain distinct. No new positive physical estimate proved, both Clay flags false.

Local checker OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s: 3,057 checks PASS (657 exact rational checks and 2,400 floating-point noncommuting matrix diagnostics). Executed blob c43ec76f426a13067dc4ee7d9aa0af8e1891b2ef. These are checks of the frame/dual algebra and quaternion polarization, not continuous Wilson integration or exact certification of the numerical controls. No Lean/Agda kernel replay or manual CI/master mutation. This is a proof design and algebraic weld, not a physical theorem promotion.


## GB6–8 follow-up — same-F OPE adapter and exact parity obstruction

[Analytical owner](YMClayP408GB3SameWitness20261215.md).
Entry f4dc1d7f mergeable. Correct the earlier A/C witness-mismatch
wording: the pinned Accepted.source already supplies hpublic :
(YangMills.hierarchy F Q).Properties o.per, whose .ope field is
exactly the existing OPECheck.from_source input. The same-F OPE
join requires no additional diagonal subsequence. Source-written
adapter in Artifacts/ym-terminal-frontier/DonorSameWitnessOPE.lean
awaits actual pinned donor Lean replay; full physical semantic,
all-field OS and same-family short-distance scope remain open.
No use of independent existential OPE.constructed.
Actual L,R commute; parity changes sector rather than annihilating
L²-R². Proposed z=(L-R)B X can even give negative numerator with
positive channel >D/2 (exact finite control). TG140 OD2–4 already
provides the nonnegative actual two-pin conditional residual test;
missing lower visibility ||E[(A_ext^*-B_ext^*)f|J]||²>=delta_G D
or other original L5 OR route. No new compulsory criterion.
340 exact local assertions PASS, executed blob
f8abcbe826e74da69161aa43640819f7cf2346ba.
No kernel, CI, physical gap or acceptance; both Clay flags false.

