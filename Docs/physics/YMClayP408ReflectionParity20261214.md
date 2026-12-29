# TG144 — reflection parity of the physical retained/detail cut

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Re-audit #1589 at e446ca98de5bfa9862a0bdba5a39e39e5356b51e. Reuse [TG143 TB2–3](YMClayP408TerminalBandCut20261214.md), [TG116 WT7–11](YMClayP408WeightedBC5Transport20261214.md), [TG142](YMClayP408ReflectedResponse20261214.md), and the existing P.408 LRB1–5 midpoint monotonicity in [Paper 3](../papers/live/Paper3YangMillsClayDraft.md). Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. Standard orthogonal involution projections, spectral calculus and monotone covariance; retain original JMD, donor, meta-introspector and reviewer attribution. New DASHI specialization is the exact parity selection of the physical bounded contrast and reflected dual, including its two separately tilted unequal-pad sectors. No new dynamical floor.

## RP1. Only one input-output parity at the midpoint

On the actual real Hilbert space of Hilbert–Schmidt operators let JX=X* (real-linear isometric involution). For real self-adjoint slice H, positive self-adjoint K, even b and equal pads m, use TG116's actual X_0=K^(m+b/2)[H,K^b]K^(m+b/2)/sqrt(Z). Then JX_0=-X_0. Let S=L+R, T=L-R and C=T/S as in WT7. J S=S J, J T=-T J and J C=-C J by joint spectral calculus, with no bounded inverse assumption. Thus C X_0 is self-adjoint. The even and odd subspaces are orthogonal for the real HS inner product. In the actual endpoint kernel isometry of WT3, J is endpoint exchange (and conjugation if complex), since the same positive symmetric K^L weights both directions.

For any test z and z_+=(z+Jz)/2, z_-=(z-Jz)/2,

    <z,T X_0> = <z_+,T X_0>,
    ||Sz||²=||Sz_+||²+||Sz_-||².

Therefore symmetrizing a physical dual test preserves its numerator and never increases its exact sum-transport cost. A nonzero numerator ensures nonzero cost after symmetry. This is the same actual WT9 receiver, not an alternative auxiliary gap. For a finite probe dictionary close its span under J (at most twice its dimension); only the even part needs to be evaluated. For a retained projection P commuting with J, Q=I-P, write P_±=P(I±J)/2, Q_± likewise. At the midpoint,

    P C X_0 = P_+ C P_- X_0 + P_+ C Q_- X_0.

There is no leakage from Q_+ and no cancellation with odd output. A general orthogonal retained feature space can be closed by adding its reflected features; the new projection commutes with J and its ordinary approximation error cannot increase, although its C-commutator need not improve. The existing geometric conditional projection commutes with J only when its retained sigma field is exchange-invariant in the actual endpoint law.

## RP2. Unequal pads, exact half-norm selection and two monotone sector tilts

Fix total padding 2m and the same partition. Let u=m+d, v=m-d (nonnegative pads; real spectral powers may be used algebraically at half-integer midpoint, but literal bridge constructions need an admitted calendar). For the self-adjoint H case X_d*=-X_(-d). In the K eigenbasis define a_ik=log(lambda_i/lambda_k). Then

    (X_d)_ik=exp(d a_ik)(X_0)_ik,
    (X_d^-) _ik=cosh(d a_ik)(X_0)_ik,
    (X_d^+) _ik=sinh(d a_ik)(X_0)_ik.

Here X_d^-=(X_d-X_d*)/2 and X_d^+=(X_d+X_d*)/2. No inverse power is applied to an operator. Formulas are entrywise; actual nonnegative pads guarantee the Hilbert–Schmidt quantities on the admitted finite-cutoff carrier. Orthogonality yields

    D_d=||X_d^-||²+||X_d^+||²,
    ||X_d^-||²-||X_d^+||²=D_0,
    ||C X_d||²=||C X_d^-||²+||C X_d^+||².

Thus the skew part always carries at least half the actual norm. More strongly, each nonzero parity sector individually has a contrast quotient at least q_0. Indeed t_ik=tanh²(b a_ik/2) is increasing in |a_ik|. The two sector weights relative to |X_0|² are cosh²(d a_ik) and sinh²(d a_ik), both increasing in |a_ik|. For any nonnegative increasing weight w, Cov(t,w)>=0 by the independent-pair identity 2 Cov(t,w)=E[(t(A)-t(A'))(w(A)-w(A'))]. Apply to each sector with nonzero norm; all relevant weighted integrals finite and t bounded. In particular q_d>=q_0, an explicit bounded-contrast specialization of existing LRB1–5 midpoint monotonicity. The same proof works for any bounded increasing function of |a_ik|, including a far-share threshold; compact bands themselves are not monotone. TG143 pays the extreme tail on its admitted witness calendar when needed.

If the skew-sector geometry yields ||C X_d^-||²>=k ||X_d^-||², the entire actual q_d>=k/2 without any estimate on the other sector. At equal pads no factor two is lost. An independently established midpoint uniform floor would transfer to every unequal pad at fixed total without loss. Do not assert that a slow unequal-pad witness is automatically a literal midpoint continuum witness: the admissible clock and source correspondence still need to be respected.

For general non-self-adjoint insertions the unpaired X need not be skew at equal padding. One can use the paired H/H* direct-sum carrier with involution exchanging the components and taking adjoints, if its norm and original period agree with the existing same-H paired source; do not identify this with an arbitrary unpaired path insertion. The explicit new calculations above concern self-adjoint marks.

## RP3. What actually remains

Select a reflected probe on the actual original geometry, even under endpoint exchange, or use another sufficient P.408 route. For exchange-invariant retained geometry, only the signed even response to the actual odd first-contrast sector and leakage from its odd detail can cancel each other. This removes all opposite-parity coupling from that particular attack exactly, but does NOT establish a uniform positive retained physical mismatch or a relative same-parity leakage bound. Both Clay flags false. A0.1, A0.2/C1, G1, literal same-H synthesis and kernel/review unchanged; 60 historical rows retained. No auxiliary criterion added. No fresh continuous Wilson source estimate or proof of mass gap.

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_reflection_parity.py: 28,665 exact rational assertions PASS; executed blob db91c68df4c20ec1710507e151583c8eaa07b1c5. Checks cover equal and unequal pads, degenerate eigenvalues, exact norm and cost splittings, monotonic sector ratios and projection parity. These are spectral algebra controls, not Wilson integration or Lean/Agda kernel acceptance. No CI, subagents or master mutation.
