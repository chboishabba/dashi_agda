# TG145 — Three consecutive slices at the original physical clock

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted, entry 26851db92.
[BC5 and TG68](YMClayP408RetainedBridgeAmplification20261210.md),
[TG143 TB2](YMClayP408TerminalBandCut20261214.md),
[TG144 RP1–3](YMClayP408ReflectionParity20261214.md).
Wilson [action](https://doi.org/10.1103/PhysRevD.10.2445), Lüscher
[transfer](https://doi.org/10.1007/BF01614090). Related gauge overrelaxation
[Brown and Woch](https://doi.org/10.1103/PhysRevLett.58.2394).
The paired electric substitution with magnetic reweighting below is a DASHI
calculation. No mixing result is imported. Retain original JMD and donor credits.

## LA1. Pay the change of stencil before estimating its terms

Keep BC5's K,H,u,v,b,Z with even b≥2 and put l=u+b−1, r=v+b−1.
Write [H,K²]=HK²−K²H. Form

    V = K^l [H,K²] K^r / (2√Z)
    A = K^l (HK²+K²H−2KHK) K^r / √Z.

These are the centered velocity and acceleration on the same three slices.
No new thermal trace. The operator calculation also works with the existing
literal width of H included and the original adjoint convention. Then

    0 ≤ D − b²‖V‖² ≤ E/12,                 b⁴‖A‖² ≤ E.
    E ≤ (81/64)b⁴‖A‖² + E_{y<1/2}.

Indeed factor out λ_i^(u+b) λ_k^(v+b) H_ik/√Z per positive eigenpair.
Put t=|log(λ_i/λ_k)|, x=bt/2, s=sinh x. The four squared multipliers for
D,E,V,A are 4s²,16s⁴,sinh² t,16 sinh⁴(t/2). Use monotonicity of sinh x/x
and s²−s⁴/3≤x². For the latter expand (16 cosh 2x−cosh 4x−15)/24,
whose coefficients above degree two are nonpositive. When y=exp(−2x)≥1/2,
sinh x≤x cosh x and cosh⁴ x≤81/64. Equal eigenvalues contribute zero.
The positive-spectrum proof passes by summation, without inverse transfer.

Thus for D>0 and R=b²‖A‖²/‖V‖²,

    R/(1+R/12) ≤ E/D ≤ (81/64)R + E_{y<1/2}/D.

The tail is o(1) precisely on the TB2 late calendar with reference cap
and fixed compact mass above 1/2, mesh first. No bound on that tail is
needed for the forward inequality. The 1/12 constant is sharp uniformly
in b by taking t→0 then b→∞. A soft sequence therefore keeps the velocity
at its full scale while losing acceleration. In particular the target
microscopic ratio is of order 1/b², never a fixed lattice gap.

## LA2. Evaluate A by a local electric change of variables

For a bounded real invariant slice mark h, use temporal frames on the two
central steps. Given adjacent slices x,y and the frame choices, the middle
slice z has product Haar weight proportional to

    exp W(z) ∏_e c(x_e⁻¹ z_e) c(z_e⁻¹ y_e),

where W is the complete spatial log weight and c the central inversion-even
Wilson electric weight. This follows by keeping both temporal gauge integrals
and transporting x and y into the z frame. Integrate those frames back with
their actual weights. No global temporal gauge on the circle is required.

For link e only, set z'_e=x_e z_e⁻¹ y_e or y_e z_e⁻¹ x_e with equal probability.
The maps are mutual inverses by substitution. Haar is preserved, and the two
electric factors exchange up to conjugacy and inversion. Write Δ_e for the
proposed change and average over the two signs. Under the middle law,

    E Δ_e h = − E [Δ_e h tanh(Δ_e W/2)].

Indeed the joint electric reference on (z,sign) is invariant under moving to
(z',opposite sign). Pairing gives the difference of the two magnetic weights
on the left and their sum times the negative hyperbolic tangent on the right.
Only incident spatial faces enter Δ_e W. This holds for every compact group
in this Wilson setting. A single orientation need not give the equality.

Put

    U = h(x)+h(y)−2h(z)−Σ_e Δ_e h
    F = −Σ_e Δ_e h tanh(Δ_e W/2).

Average signs in both terms. A is exactly the padded insertion of U+F.
In TG68 coordinates it is the conditional mean given the two outer pins,
under the original bridge isometry. V uses (h(x)−h(y))/2. The two terms
are even under reversal. These substitutions are inside a linear conditional
mean, before any squaring. They are not identities for raw variances.

For a simple Wilson loop with unitary link matrices in traversal orientation,
expand each product around z, using a_e=x_e−z_e and d_e=y_e−z_e.
At a single changed link the proposed matrix is exactly
z_e+a_e+d_e+a_e z_e* d_e or its reversed version (also for inverse traversal).
Thus U consists of all terms with ≥2 distinct replacements from the x or y
expansions, minus the single replacements by the averaged mixed product.
All constant and linear terms disappear pointwise. For normalized real trace,

    |U| ≤ Σ_{e<f} (‖a_e‖‖a_f‖+‖d_e‖‖d_f‖) + Σ_e ‖a_e‖‖d_e‖.

Use operator norms and telescope the original product once, then telescope
each changed prefix once more, leaving only unitary factors around each
pair. This avoids a length-exponential Taylor bound. F retains its exact
bounded nonlinear coefficient. Neither term has been Taylor truncated.
The product estimate assumes distinct links. The change of variables itself
needs no such assumption. For temporal path marks only LA1 is claimed.

## LA3. Remove an exact cancellation and test the remaining sign

Use the same letters U,F for the two integrated two-step kernels, before
padding. Let P B=Σ_λ Π_λ B Π_λ with full transfer eigenspace projections.
This is the orthogonal projection onto commuting HS operators, also with
degenerate eigenvalues. At finite volume bounded insertions in the continuous
bounded two-step kernel are HS. As P commutes with both pads and
P(U+F)=P R₁=0, one may delete PU and PF together. This removes precisely
twice the squared padded PU norm from the sum of separate squares. It
requires no quantitative lower bound on spacings. No efficient algorithm
for the continuous projection is assumed.

[Exact checker](../../scripts/check_ym_local_acceleration.py) uses the
[TG142 strip](YMClayP408ReflectedResponse20261214.md) with exp β_t=3,
exp β_s=2. It sums all 128 middle and 128 right link states for each left
representative, with both outer spatial half weights. The four independent
powers I,K,K²,K³ span the commutant by simple spectrum. The table gives
‖U+F‖²/(‖U‖²+‖F‖²) with pads l=r=4 applied to each term.

| Mark | Original | After deletion |
|---|---:|---:|
| P or Q | 0.0000014191 | 1.40238 |
| PQ | 0.0000017281 | 1.96794 |

Nevertheless the cleaned signed cross Gram BᵀC+CᵀB, with columns the
padded cleaned U,F on P,Q,PQ respectively, has leading principal signs
+,+,− for pads (0,0),(1,2),(4,4). The Schur complement gives an explicit
negative test: for leading block M and last off-diagonal column g take
(−M⁻¹g,1), approximately (−1.80508,−1.80508,1) at (4,4).
Thus even checking every basis loop individually misses destructive
interference. This finite-group control refutes a universal sign inference
from the decomposition alone. It is not a 4D compact-simple counterexample.

6,545 exact checks passed locally including noncommuting quaternion subgroup
substitutions (one orientation alone fails), strip identities and stencil
controls. TG142 cross transport, TG143 and TG144 replayed. Analytical
derivation and finite checks only. No continuous integration or kernel claim.

Next calculate the mixed-loop Schur loss on the original padded Wilson
measure using the LA2 shared-face differences in both reflected histories.
Keep the velocity Gram as denominator and sum the signed contributions
before estimating. A common positive lower bound for R on late witnesses
remains open. The stencil change does not solve collective attenuation.
