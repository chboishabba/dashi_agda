# TG129 — fully occupied cut links and their normalized overlap

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 05107aa24. Use [TG128 CP1–8](YMClayP408CutPair20261214.md), [TG80 quaternion transport and TG68 BC5](YMClayP408RetainedBridgeAmplification20261210.md), [TG101 endpoint reveal](YMClayP408EndpointSwapPurity20261213.md). Wilson DOI 10.1103/PhysRevD.10.2445. The exponential-family affinity identity is classical, see Frank Nielsen, DOI 10.3390/e24030421. Preserve reviewed donor and JMD provenance. The projection estimate and its application along CP4 below are local deductions. Work in defining SU(2) on the nonaliased lattice. No change to the physical measure or clock.

## MC1. Integrate a matching exactly

Choose cut spatial links I at time zero sharing no spatial plaquette. Keep every other cut coordinate z at both times. In the two open halves retain complete histories x,x' in reflected coordinates, including temporal links. Use unnormalized half measures b_z with just the incident temporal faces of I stripped. They are identical by reflection. Leave the spatial faces of I out of the exterior weight too. For e in I let A be beta times its four oriented spatial staples summed, Y(x),Y(x') the two unit temporal staples in its frame, s its current paired coupling. For raw cut quaternion t the omitted exponential is

    exp(t · (A+s(Y+Y'))),     |A| <= 4 beta.

All constant face factors cancel in normalized expectations. By Haar integration on S³, Z(v)=2 I_1(|v|)/|v| with Z(0)=1 (integrate the marginal 2 sqrt(1-u²)/pi by its power series). Hence the full kernel is the product of Z(A+s(Y+Y')). No truncation of shared cycles or conditioning away their temporal gauge integrals. Split each factor with B=A+2sY, B'=A+2sY':

    C_e = Z((B+B')/2)/sqrt(Z(B) Z(B')),     C = product C_e.
    d rho_z(x) proportional to d b_z(x) product sqrt(Z(B)).
    H_z = integral C d rho_z d rho_z,    d P_z = C d rho_z d rho_z / H_z.   (MC1)

P_z is the actual conditional two-half marginal. The exterior density includes H_z times the square of the arm normalizer and the untouched exterior weight. C_e is a Gram inner product of positive unit functions exp(t·B/2)/sqrt(Z(B)). It is invariant under a simultaneous endpoint frame change. No independent gauge rotations of the two staples.

For each CP2 update include its link in the integrated set (either cut, or add a second set at T). Write V=A+s(Y+Y'), D=Y+Y'. The exact likelihood after integration is

    L=Z(V+hD)/Z(V),    w=L/E_P L,    exp(-2h)<=L<=exp(2h).      (MC2)

P here denotes the old full marginal on retained coordinates. The means in CP2 are E_P F and E_P LF/E_P L. Insert w directly into the common centered CP4 bracket. This also integrates the score fluctuation in the updated link. In particular using C_new/C_old alone misses both arm factors, and dividing by a conditional mean at z misses the exterior tilt. At V=0 the formula remains regular. For s=0 the old C_e is one. A simple sign check takes Y'=-Y, for which L=1 even if both diagonal factors change. These identities apply at arbitrary occupations of all other chords.

## MC3. A uniform estimate after physical normalization

For any m selected links with s=beta>=1, even at intermediate CP laws, we have

    E[C | all except the m upper opposite spatial links] <= q^m,   q<1,   (MC3)

where C uses those m links, the conditioning is on the original raw lattice including the cut, and q is absolute. One may also include other factors bounded by one. Here is the proof, which avoids any uniform regular-staple assumption.

Put f=log Z. Its Hessian is the covariance of t. On directions perpendicular to v the eigenvalue is at least c/(1+|v|) by the axial interval argument of CP7 (the transverse second moment). The radial eigenvalue is nonnegative. On v=(1-u)B'+uB, d=B-B', the length of the component of d perpendicular to v is |B' wedge B|/|v|. To avoid a small B' denominator choose the LARGER endpoint as reference. Then |v| is at most its length. This gives a lower bound by the projection perpendicular to the larger endpoint only. For the fixed B' needed below use instead the following dichotomy.

If |B|<=2|B'|, the perpendicular length is at least half |Proj_(B' perp) d| almost everywhere (zero endpoints by continuity or the trivial equal pair). If |B|>2|B'|, a purely radial change may cost only order one even at large beta. The radial eigenvalue is >=c/(1+|v|)^2 by CP7. Thus when |B|>=1 this second case already gives a constant Jensen deficit, since |d|>=|B|/2. When |B|<1 both eigenvalues have an absolute floor. Integrating with the midpoint Jensen weight min(u,1-u)/2 of mass 1/8, and using |B|,|B'|<=6 beta, proves for any plane P perpendicular to B'

    -log C_e >= c min(1, beta |Proj_P(Y-Y')|²).                 (MC4)

For B'=0 any plane works by the second case or equality.

Conditional on all but the opposite links, the upper Y's are independent. Their free links are spatial translates in time of the chosen set, hence have no common face. Each conditional density is exp(G·Y)/Z(G), |G|<=6 beta by orthogonal transport. Choose a two-plane P perpendicular to BOTH G and B'. The projected Haar distribution is uniform on the unit disk (two pairs of polar coordinates), and the remaining circle average at p is I_0(|G| sqrt(1-|p|²)). Therefore the planar density is at most

    I_0(r)/(pi Z(r)) <= K (1+r),    r=|G|.

Indeed the circle integral is <=K' exp(r)/sqrt(1+r) by 1-cos theta >= 2 theta²/pi² on [-pi,pi], and a cap of radius (1+r)^(-1/2) gives Z(r)>=c exp(r)/(1+r)^(3/2). Thus a disk of radius a/sqrt(beta) about ANY projected Y' has probability <=7 pi K a². Choose a positive a making this <=1/2. MC4 now gives q=(1+exp(-c min(1,a²)))/2. The argument uses the actual opposing temporal face in G. It works even for vanishing resultants, and for a plane chosen after conditioning. Multiplication proves MC3.

## MC5. What survives on the signed inventory

MC3 remains true given z alone by the tower property. By MC1 and Cauchy,

    H_z <= integral C² d rho_z² / H_z = E_P[C|z] <= q^m.       (MC5)

Thus even the conditional normalizer is exponentially small. More sharply, for any nonnegative exterior weight J independent of the exposed opposite links given the rest,

    E_P[J 1_{C>q^(m/2)}] <= q^(m/2) E_P J.                    (MC6)

Choose the CP1 spanning tree containing all longitudinal lines opened at one seam (connect by a transverse tree). In this permanent fully occupied inventory at time zero choose a plaquette-conflict free subset by CP7 coloring. Discard the changing link and its conflicts before each step. This leaves at least (N²(N−1)−13)/13 available members, regardless of the restoration order. For an update at T use the same zero-cut inventory. In particular all four marks, their deterministic centers and the integrated likelihood MC2 avoid the exposed opposite links, for the stated physical buffers. Apply MC6 with J the absolute value of the COMPLETE signed centered CP4 integrand after MC2. For m=ceil(log²(1/a_mesh)) the entire large-affinity sector contributes less than every mesh power under the CP3 polynomial calendar, even summed over updates. On positive inner witnesses this is o(D_j) in the inherited ordered limits. No exchange of the late and mesh limits.

There is a necessary negative control. The same exponential bound holds at the exact forest start where every centered reflected Gram vanishes. Even a product of spectator factors independent of both marks under the arm law cancels completely between numerator and H_z. Hence MC6 removes the atypical high-overlap sector only. Dropping H_z or treating small affinity as small physical transmission would be invalid.

## MC7. Eliminate the arm scale before the next estimate

At fixed z put k(x)=integral C(x,y) d rho_z(y). For a mark F let m_F=integral F k d rho_z/H_z. The conditional covariance has kernel (C-k tensor k/H_z)/H_z against rho_z squared. A scale-free numerator follows by taking TWO independent physical pairs (x,y),(u,v) given z:

    Cov_z(F,Theta F) =
      E[(F(x)-F(u))(F(y)-F(v)) (1-R) | z]/4,
    R = C(x,v) C(u,y)/(C(x,y) C(u,v)).                         (MC7)

Indeed swapping y,v reverses the bracket and transports the probability by R. The unconditional Gram adds Var_z m_F to the averaged conditional covariance. In R all diagonal arm factors cancel exactly. For each e its log contribution is the negative mixed rectangle of f(A+s(Y+Y')), hence

    -log R_e = s² integral_[0,1]² (Y_x-Y_u)^T Hess f(A+s(Y_u+t(Y_x-Y_u)
                       +Y_v+r(Y_y-Y_v))) (Y_y-Y_v) dt dr.

It can have either sign. By splitting MC7 at R=1 and swapping, replace (1-R)/4 by (1-R)_+/2 exactly, a bounded coefficient even when H_z is tiny. Use the SAME pairs for U,W before any inequality. This also gives a second truncation: each of the two direct pairs obeys MC6, so their union of exceptional events costs at most twice the previous probability with bounded coefficient. No corresponding assertion about the crossed pairs is needed.

## MC8. Finite change of both normalized pieces

Include the changing link in I alongside the permanent subset, with its own cut if needed. Keep the old exterior law p and old conditional pairs. Write b=E[w|z], l<=w<=u with l=exp(-4h), u=exp(4h). Let d=w(x,y)w(u_1,v)/b and d_cross=w(x,v)w(u_1,y)/b where u_1 denotes the second upper history. The signed change of the conditional part **including** exterior reweighting is the old two-pair expectation of the MC7 mark difference product times

    T = ((d-R d_cross)_+ - (1-R)_+)/2.                          (MC8)

Indeed the new conditional pair probabilities have density w/b, the new exterior density is b, and the new swap ratio is R d_cross/d. This formula never divides by a small arm overlap. For d,d_cross in [1/M,M], M=exp(12h), the upper difference is at most max(M-1/M,M-1) by splitting at R=1, and the lower difference is >=1/M-M by splitting at R=1/M² and R=1. Thus |T|<=(M-1/M)/2.

For the exterior part use c_F from CP2 and a_F=E[F-c_F|z], g_F=E[(w-1)(F-c_F)|z]. Its exact increment integrated against p is

    ((a_F+g_F)²/b - a_F²)
      = 2 a_F g_F - (b-1) a_F² + (g_F-(b-1)a_F)²/b.            (MC9)

The squared global shifts about c_F cancel. Thus only the last square is nonlinear here, with numerator Cov_z(w,F)². It is bounded by (u-l)² Var_z F/4 before division, by the bounded range variance inequality. Neither the square nor the exterior linear terms can be discarded in the signed U,W combination. MC8 and MC9 are an increment under one old law, with all varying normalization explicit. MC6 applies to MC8 by the uniform bound and to the conditional moments in MC9 by bounded marks and b>=l.

## MC10. Remove the switching surface and the quadratic remainder

There is a smoother exact choice than clipping. In the integral of MC8 replace T by

    ((d-1)-R(d_cross-1))/(2(1+R)).

Indeed the signed determinant density times the product of mark differences is invariant under swapping the two lower histories. Its old routing weight 1/(1+R) and the swapped weight sum to one, for BOTH old and new determinants. This also works on R=1, even if the new determinant changes sign there. Directly expanding the clipped formula at a tie need not work.

Write S(x,y)=D dot grad f(V) minus its global old mean. Put B=E[S|z] and A(x,y,u_1,v)=S(x,y)+S(u_1,v)-B, with A_cross obtained by swapping the lower histories. Use the current global mean for the crossed score too. The smooth coefficient per unit coupling is exactly

    (A-R A_cross)/(2(1+R)).                                    (MC10)

It is bounded by 6. In MC9 the derivative is 2a E[S(F-c)|z]-B a² with c the current global mean and a=E[F-c|z]. These are derivatives of the increments at h=0. The moving center cancels from the global difference. At fixed finite volume integrate these two derivatives along each chord from zero to beta. This pays the entire MC9 quadratic remainder, with no assumption on a density of near ties.

Quantitatively the log likelihood has first derivative bounded by 4 and second derivative bounded by 8 (difference of two tilted variances of a variable in [-2,2]). The same holds for log b by conditioning before tilting. Hence |d''|<=168 exp(12h), including crossed configurations. The smooth replacement has Taylor error <=42 exp(12h) h² by convex weighting. In MC9, |w''|<=24 exp(4h), |c_F-E F|<=2h exp(4h)||F||_infty and the square estimate above give error O(h² ||F||_infty²) uniformly for h<=1. Thus on a finite partition of maximum width h the total error is O(beta N³ h ||F||_infty²). MC6 applies directly to the bounded derivative integral with no inverse step-size cost.

Next estimate the signed integral of MC10 and the two exterior linear terms on typical histories. In particular separate the common score B from both direct and crossed scores and test its covariance with the conditional marked Gram on the retained grid. The relative BC5 margin and B2/L5 remain open. A0.1, A0.2/C1, B1/B3 same-H scope, G1 and V1/V2 unchanged. Both Clay flags false.

[Local controls](../../scripts/check_ym_matched_cut.py) and [scalar source](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean). No kernel or independent acceptance claim.
