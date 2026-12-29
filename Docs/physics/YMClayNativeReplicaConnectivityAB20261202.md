# Actual source connectivity estimate for A and B — two-copy active-factor switch

2 December 2026. Status: mathematical proof written below; exact finite rational regression executed; not an Agda kernel proof and not a proof of the weak-coupling physical rate or summable refinement tail.

## 1. General finite product-Haar source, not an assumed mixing theorem

Let V be the finite native bond set, H product Haar (or any identical product reference law on both copies), and w_i, v_i strictly positive bounded measurable interaction factors on finite scopes T_i subset V. The two densities are W(u)=product_i w_i(u_Ti) and V(v)=product_i v_i(v_Ti). The use of V for a density in formulas below is distinct from the bond set. All integrations in the following argument are finite products of Haar integrals and finite sums. Measurability and integrability hold for continuous positive factors on a compact group; finite minima preserve continuity. This is ordinary mathematical analysis, not an assertion that the repo's legacy total-functional integration is a concrete Borel realization.

For a pair (u,v) let a_i=w_i(u_Ti)v_i(v_Ti). For A subset T_i, let sigma_A exchange the coordinates in A between copies. Set b_i=min_{A subset T_i} a_i(sigma_A(u,v)), r_i=a_i-b_i. Then b_i>0, r_i>=0, and b_i is invariant under every partial swap. If w_i=v_i, a_i and r_i are invariant under the full scope swap. Expand exactly

  W(u)V(v)=sum_{D subset factors} M_D(u,v),
  M_D=product_{i in D} r_i product_{i not in D} b_i.

This defines the normalized joint law of u,v,D with denominator Z_W Z_V. Its (u,v) marginal is the original independent two-copy product of the two Gibbs laws. Conditional on u,v the activation indicators are independent with probabilities r_i/a_i. There is no assumption that the unconditioned activation process is independent.

## 2. B: exact covariance restricted to connecting active factors

Take w_i=v_i (same original Wilson density), local F and G supported on X and Y. Let K_X(D) be the union of components of the hypergraph of active scopes meeting X, including isolated sites. Define B_bad={K_X(D) intersects Y}. For each D in B_bad complement swap all sites in K_X(D). This is an involution preserving product Haar: the set of sites depends only on D. Every active scope is either fully inside or fully outside K_X(D), so each active r_i is invariant; every inactive b_i is invariant even under a partial swap. Thus M_D is unchanged. F(u)-F(v) changes sign and G(u)-G(v) is unchanged. Hence the integral of M_D times their product is exactly zero, for each nonconnecting D. Overlap of X and Y gives the trivial bad event and no cancellation claim.

Expanding the two-copy covariance identity gives

  2 Cov_mu(F,G) = E[(F(u)-F(v))(G(u)-G(v))].
  2 Cov_mu(F,G) = E[(F(u)-F(v))(G(u)-G(v)) 1_B_bad].
  |Cov_mu(F,G)| <= (osc F)(osc G)/2 * P(B_bad).

This bounds the actual signed normalized covariance, not a global joint-density L-infinity difference. Therefore it can bypass the stronger absolute C_X,Y estimate for the dense marked route. Both disconnected directions are removed by an explicit source-preserving involution. No generic receiver or unidentified cluster functional appears in this argument.

## 3. Actual Wilson strong-coupling estimate and its limitation

For the normalized Wilson plaquette factor w_p=exp(beta*(t_p-1)), t_p=Re Tr(U_p)/N in [-1,1] and beta>=0, exp(-2 beta)<=w_p<=1. Consequently a_p<=1, b_p>=exp(-4 beta), and r_p/a_p<=p_beta=1-exp(-4 beta). This bound is for the literal original 4D Wilson source. On a periodic lattice of side at least 3, each positive bond belongs to six plaquettes and a plaquette has four distinct bonds. A shortest connecting active-hyperedge path can be chosen with distinct plaquettes and at most 18 choices of next plaquette/bond at each step. Conditional independence gives probability at most p_beta^j for a specified j-plaquette path; integrating this conditional bound gives the same unconditional bound. Union over starting bonds in X and paths gives

  P(B_bad) <= |X| sum_{j>=d_graph(X,Y)} (18 p_beta)^j
           = |X| (18 p_beta)^d / (1-18 p_beta)

when 18 p_beta<1. Cap the bound by 1. This is a finite-volume-uniform strong-coupling covariance bound, not a weak-coupling result. The repo's existing 18 tanh(beta) Dobrushin estimate is already stronger at small beta; do not count the displayed estimate as a numerical improvement. For beta(a)→infinity, p_beta→1 and this path bound becomes unusable. A physical lattice-distance estimate must yield a rate at least m_phys*a in lattice units, not just q(a)<1.

## 4. A: exact refinement difference restricted to connected changed factors

Use the two distinct weights above, with defect set D0={i : w_i and v_i differ as functions}. Define A_bad to mean that K_X(D) meets a scope of an ACTIVE factor i in D0. On its complement the same swap sigma_K preserves every inactive factor b_i and every active factor: active changed factors are disjoint from K; active unchanged factors are either fully swapped or untouched. Therefore F(u)-F(v) has zero contribution from every nonbad active set. The exact identity is

  E_W F-E_V F = E[(F(u)-F(v)) 1_A_bad],
  |E_W F-E_V F| <= osc(F) P(A_bad).

For the actual fine/native dyadic refinement, lift the bare coarse law to the fine coordinates by using its density W_b(B_n U) relative to original fine product Haar, where B_n is the existing disjoint pair holonomy. The unweighted Haar pushforward is the product coarse Haar by the existing pair reparametrization; hence the lift has partition Z_b and its pulled-back observable expectation is exactly the coarse expectation. The fine law is W_f(U). Both are finite products on the same fine carrier: fine plaquette factors and lifted coarse plaquette factors, taking absent factors to be 1. The lifted coarse plaquette depends on its actual coarse-boundary fine paths. Choose F on this carrier to be the actual compatible pulled-back observable. The preceding bound therefore applies to the original E1 refinement cross-numerator divided by Z_f Z_b, without assuming bare and effective laws coincide. General renormalized observables retain their additional transport error.

This is a literal quantitative connectivity bound for each finite source, but the naive bare fine/coarse factor list has changes everywhere. It does not establish a summable bound as n increases. The needed source theorem is that after exact common-carrier RG reduction the unchanged interacting factors can be retained as common factors and actual changed factors have a small local activation/connection probability, including every exceptional term. A sufficient bound is P(A_bad)<=delta_n with sum delta_n finite (or weighted osc(F_n) delta_n finite). Even better, for differing positive factors split a_i into three nonnegative pieces: b_i (all-swap orbit minimum), s_i-b_i (ordinary symmetric active), a_i-s_i (oriented defect), where s_i=min(a_i,a_i after full scope swap). The first is invariant under all partial swaps and the second under full swap even for different factors; only the third is a defect. Repeating the involution proves the same A estimate with the defect event defined by the oriented defect label, not all changed active factors. This separates large common interaction from small asymmetric changes. Conditional defect probability equals (a_i-s_i)/a_i. In particular it is bounded by eta_i if the full-swap weight ratio lies in [1-eta_i,1+eta_i]. Such relative defect control must be proved on the actual effective actions; not assumed from small bare differences.

## 5. Reverse payment at the physical scale

A and B now have an explicit geometrically defined positive auxiliary measure and connection event on the actual finite product source. This is a different finite-source proof of the sufficient signed expectation bounds, not a proof that the auxiliary connectivity is subcritical on the physical trajectory. For A the event is connection to oriented changed factors, for B it is connection of two physical supports. The sufficient physical estimates are

  sum_n osc(F_n) P_n(S_n connects to oriented defect) < infinity,
  (osc F)(osc G)/2 P_a(X connects Y) <= A_FG exp(-m_phys d_phys), m_phys>0,

or sharper signed cancellation estimates if the nonnegative auxiliary connectivity bound is too strong. At weak coupling the direct activation bound above gives no suppression. The correct next proof must use actual renormalized interactions, gauge quotient, connected localization and exceptional sectors, or a different proof route. Do not assume a uniformly contracting coarse influence from exact Haar change of coordinates. Do not identify the two-copy interaction graph with published polymer activities without a source proof. If absolute local-marginal norm is stronger than the signed bound needed, prefer the signed bound.

## 6. Verification

scripts/check_ym_native_replica_connectivity_20261202.py: executed locally with Python exact Fraction arithmetic: PASS, 8 positive coupled factor graphs, both A/B, 110656 exact rational assertions. Covers expansion, normalization, active-component swap invariance and sign reversal, cancellation, direct moment/covariance agreement, and the event bound. This tests the two-label proof on finite binary states, not continuous SU(N), the three-label variant, the source RG scale, or the Agda kernel. No CI. No Clay promotion. A/B physical summability and uniform weak-coupling localization are not completed by this cut.

## Published source scope

Bałaban CMP116 (1988), Cluster Expansions, publisher abstract describes the small-field effective-action construction: https://www.researchwithrutgers.org/en/publications/renormalization-group-approach-to-lattice-gauge-field-theories-ii/
CMP119, Convergent renormalization expansions, publisher abstract states complete effective density form preservation including large-field domains and convergence for superrenormalizable models: https://www.researchwithrutgers.org/en/publications/convergent-renormalization-expansions-for-lattice-gauge-theories/
These are not an unconditional proof of the 4D continuum and IR mass gap. In the inspected repo BalabanLiteralWilsonMarkedLocalizationSourceExact still assumes the marked expansion and rooted charge estimate; BalabanTopDownSummableRGIncrementLeafEliminationExact assumes SmallEffectiveCouplingHistory and an actual source pair. Do not promote metadata standardImported to actual native source inhabitation.
