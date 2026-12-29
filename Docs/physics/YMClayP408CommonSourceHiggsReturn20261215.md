# PM40–42 — common-action Higgs, radion and Wilson conditional response

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry 9251e8c0. Original donors #1106 first-Tits V6,
#1241 orbifold scalar interval and physical-radius conditional
normalization, KKE6OrbifoldIntervalBoundaryELMaxCut20261025.md,
scripts/check_kk_e6_orbifold_interval_higgs_bvp.py,
check_kk_e6_orbifold_interval_even_hessian.py (existing 18-even
comparison, not rerun), check_kk_radion_reduced_action.py,
check_kk_joint_e6_qcd_spurion_radion_pressure.py,
EngineeredGravityProjectedRadialSchur20261203.md W56,
EngineeredGravityCombinedSourceReverse20261202.md W26–28,
CommonEffectiveActionVariationExact.agda, TG102 HR4 and PM34–39.
Prior mathematics: scalar Robin variational equations, perturbation
of isolated eigenvalues, Schur complements, circle KK Weyl
normalization, conditional covariance, biased product Fourier
basis. Preserve original Wilson/Balaban, Leng/Moreau/Nortier
DOI 10.1103/PhysRevD.103.075010, Barceló/Mitra/Moreau
DOI 10.1140/epjc/s10052-015-3756-3, JMD, donor/reviewer attribution.
No antigravity demonstration, collider promotion or Clay gap.
No numerical fit of source parameters to measured mass.

## PM40. Source-derived short-interval relaxation and pole

The original source along Phi=a E32, Chi=b E33+t E21 is
V=a^4+a^2t^2-2a^2+b^4+4b^2t^2-2b^2+t^4-2t^2+2.
Identical fixed-plane terms W=-mu2*t^2/2+lambda_b*t^4/2.
Use the exact existing *conditional* small-interval normalization
E_e(f)=int_0^1 [|f'|^2/(2e^2)+V(f)] du+W(f(0))+W(f(1)).
Its physical scale comparison takes high scale vH=10000 GeV,
radius 1e-24 m, e=vH*pi*b0=0.00015920745593032918 with
hbar c conversion. Canonical comparison kinetic metric only,
not a derived physical 5D action. Do not transplant the
length-one BVP or its Hessian to this radius.

At fixed mean x write f=x+e^2 w+O(e^4).
The mean-zero variational equation is w''=-2 grad W(x),
w'(0)=grad W(x), w'(1)=-grad W(x), hence
w=grad W(x)*(u-u^2-1/6).
Its zero mean eliminates the linear bulk potential term;
integrate |w'|^2/2 and endpoint products to obtain

 E_eff(x)=V(x)+2W(x)-e^2 |grad W(x)|^2/6+O(e^4).

This is a local smooth expansion at bounded x, not uniform
near singular homogeneous Hessians. One can justify the
expansion by the implicit function theorem on mean-zero
H^2 functions with the Neumann inverse and the Lagrange
multiplier for the mean constraint, including the boundary
equations (or the equivalent mean-zero weak H^1 equation).
At a nondegenerate stationary mean x0 of F=V+2W, write
F1=-|grad W|^2/6, H0=F''(x0). Then

 x_e=x0+e^2 d+O(e^4), d=-H0^-1 grad F1(x0),
 H_eff=H0+e^2 (F1''(x0)+F'''(x0)[d])+O(e^4).

Both profile relaxation AND the mean shift are compulsory.
The constant-mode kinetic metric correction is O(e^4)
because the harmonic lift has mean zero and O(e^2) norm.
Equivalently the nonconstant Schur return has leading
e^2 W''^2 sum_(k even>=2) 8/(k*pi)^2=e^2 W''^2/3
on the original Neumann cosine basis, and the spectral
parameter affects this inverse only at O(e^4) for bounded
poles. Boundary trace form is relatively bounded by the
Neumann gradient in 1D. The higher-order terms are
asymptotic at the stated fixed branch, not certified
finite-e error enclosures.

The homogeneous source already has exact a^2=1-t^2/2,
b^2=1-2t^2, mu2=3+(2lambda_b-13/2)t^2.
The relaxed quartic is lambda_b-13/4, i.e. reduction
17/4 from the unrelaxed 1+lambda_b. Static light curvature
is t^2*(8lambda_b-26); not itself a pole (kinetic return).
Use original lambda_b=4,t=.0246, mu2=3.00090774.
No measured mass used in forward evaluation. The original
three-amplitude homogeneous lowest canonical pole gives
601.79983404 GeV under the conditional scale vH. Actual
scaled-momentum Robin BVP at e above has mean t about
.02460051, end-minus-midpoint t=4.67048927e-10.
The leading pole derivative in e^2 is +5.9728467331
(dimensionless mass squared), i.e. +.0125784207 GeV
in mass at the reference e. 16-cosine-mode Ritz
energy-dependent Schur gives 601.81285842 GeV. The
finite-mode leading missing tail has the explicit
positive W''^2*(1/3-sum_even<=16 8/(k*pi)^2) coefficient;
do not conflate a finite Ritz pole with a certified
interval eigenvalue. Numerical tests at e=.002,.001 and
physical comparison e, 4,8,16 modes. Leading mean shift
d=(-.24857663,-.99475824,20.20642421). No claim about the
full 18 even gauge-quotiented scalar operator, odd tower,
quantum self-energy or physical source normalization.

Backward target only: if h=vH*t with this convention,
and the desired pole is approximated by static relaxed
curvature, then lambda_b=13/4+m_H^2/(8h^2) is about
3.2823080967 for inherited 125.065 GeV and h=246 GeV.
This is not a derived coupling, and finite kinetic
metric/pole normalization and radiative corrections
would modify it. The forward donor lambda_b=4 is not
changed. In particular the short-interval effect is in
the wrong direction and far too small for this conditional
source. The previous golden candidate is a distinct
comparison, not a source eigenvalue.

## PM41. Minimal common-metric radion source, not a chosen mixing

For the conventional unwarped circle/interval zero-mode
Einstein frame write b/b0=exp(r), g_J=exp(-r)g_E.
At fixed coordinate interval and fixed original bulk
scalar amplitudes, bulk potential weight is exp(-r)
and localized potential weight exp(-2r). The four-
dimensional zero-mode scalar kinetic term is independent
of r under these minimal weights. Canonical radion
q=sqrt(3/2) M_Pl r, reduced Planck mass convention.
Consider U=exp(-r) V_bulk(h)+exp(-2r) V_brane(h)+U_r(r).
Here both potentials are in physical four-dimensional
energy density units and U_r is independent of h.
At r=0 and a stationary h, V_bulk,h+V_brane,h=0, so

 U_qh=V_bulk,h/(sqrt(3/2) M_Pl).

This is an actual mixed derivative of this *declared*
minimal source rather than independently chosen mixing.
Using the existing conditional homogeneous scalar
normalization V_bulk=vH^4 V6, h=vH f and reduced
M_Pl=2.435e18 GeV gives norm approximately
4.94278762e-8 GeV^2. The two heavy-amplitude entries
vanish at the homogeneous branch (floating residue in
b). Weyl's eigenvalue bound for Hermitian canonical
mass-square blocks gives ordered eigenvalue shifts
at most the norm of the offdiagonal perturbation when
the diagonal blocks are held fixed. Even near degeneracy
this is not a hundreds-of-GeV^2 effect. For a heavier
radion the downward pole correction is bounded by
||U_qh||^2/(m_radion^2-t) when the denominator positive;
near a collision use the full block, not the divergent
perturbative formula. The conditional minimal mixing
cannot explain either the 440 GeV^2 golden comparison
correction or the much larger conditional 601.8 GeV
source discrepancy. It does not constrain nonminimal
source vertices, diagonal changes, warping, quantum
terms or a different Planck/kinetic metric. Actual
stationary radion and brane metric/junction solution
is not supplied. The prior selected free determinant
no-go in check_kk_joint_e6_qcd_spurion_radion_pressure.py
already excludes its own same-radius Minkowski branch;
it is not a theorem for the actual orbifold quantum
action. Do not combine those different model branches.

The useful common-action requirement is therefore a
derived dimensionful bulk/brane scalar and metric action,
its stationary vacuum (including constraints), gauge
quotient, actual kinetic inner product, full spectral
self-energy and joint GR stress variation. Independent
potential curvature and pole residual rather than a
chosen mass exponent. Higgs color-null boundary unchanged.
No claim that a gravitating or antigravity material
mode is a pure YM physical state.

## PM42. Wilson local source Hessian with exact signed colour return

Use the ACTUAL PM34 full original pair measure, with
unordered raw link values and replica sign coordinates.
Choose deterministic independent colour I of raw links
(no two share an original plaquette); the link conflict
graph has degree at most 18, hence <=19 colours suffice
by greedy coloring for a nonaliased 4D periodic lattice.
Fix unordered pairs and all signs outside I, denoted Q.
The original action is exactly A0+sum_(i in I) h_i sigma_i
because each original plaquette contains at most one
such sign. h_i are actual signed Wilson fields, not
new couplings. Conditional signs independent with
m_i=tanh h_i, v_i=1-m_i^2=sech^2 h_i>0.
The complete conditional log partition contributes
sum log(2 cosh h_i) for counting reference (or log cosh
for probability reference); response derivatives are
m_i and v_i. In particular for actual smoothly varying
source parameters x,y the contribution to the mixed
negative-log-partition Hessian is
-sum_i[m_i partial_xy h_i+v_i partial_x h_i partial_y h_i],
plus the retained direct A0 term. This is the exact
common-source direct/response distinction, not an
assumed positive stress covariance. Partial derivatives
must be on the same finite source; no metric continuum
identity asserted.

Let Wd=Delta W, Kd=Delta K from PM36. In defining SU2
each stress star is degree <=2 in signs from I:
z_e is a sum of plaquette traces of degree <=1,
each three-link staple is <=1 (its parent plaquette
has at most one selected link), so z_e^2 and |r_e|^2
are <=2. This is true for both interior and exterior
stars and includes all nonlocal marks in Wd.
Under the original biased conditional product define
b_A=prod_(i in A)(sigma_i-m_i) and V_A=prod_(i in A)v_i.
Distinct subsets give orthogonal functions with norm
squared V_A, including b_empty=1. For Kd write
Kd=k_empty+sum_i k_i b_i+sum_(i<j)k_ij b_{ij}.
Then the complete conditional product is exactly

 E[Wd Kd|Q]= E[Wd|Q] E[Kd|Q]
          +sum_(1<=|A|<=2) k_A E[Wd b_A|Q].

Only pairs in a union of two incident plaquettes can
appear in a local star. No high mark harmonics need
be approximated. Cauchy yields

 |Cov(Wd,Kd|Q)| <=
 sqrt(Var(Wd|Q) * (sum_i k_i^2 v_i
                         +sum_(i<j) k_ij^2 v_i v_j)).

One may use the smaller exact projected mark norm
sum E[Wd b_A|Q]^2/V_A in place of Var(Wd|Q).
This applies the W56 accessible-subspace payment in an
actual biased Wilson metric, with complete susceptibility
weights, before unsigned estimates. The original full
pair marginal of Q remains. No claim fields |h_i| are
uniformly large; the surviving outer product is not zero.
Colour elimination can produce new interacting factors;
never multiply colour suppression or assume the remaining
conditional law has original plaquette degree. This
is an alternative source-specific exact local integration
of PM36, not a commutation with affine/angle projections.

On the actual PM18 crossing, the expectation over Q
of the displayed complete product divided by
8s(E_s+epsilon) integrates to log 2. Keep original
moving marks, reflection guard and normalization.
PM27 screen only after complete assembly as before.
The sharp local signed conditional response now has
single and pair susceptibility weights, and the
remaining backward requirement is their physical
relative aggregate together with the outer product.
No uniform integrated estimate or strict reserve proved.
No new compulsory gate. L5.b/c OPEN; both Clay flags false.

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
python scripts/check_ym_common_source_higgs_return.py:
360 mixed exact rational/symbolic and floating checks PASS.
Executed blob ec25ea206667a8f5e899779b9bc1d0b231c10548.
Initial larger-e perturbation tolerance failed; used the
small-e asymptotic regime and explicit finite cosine tail
rather than comparing finite-mode derivative to infinite
one. Checks original source equations/mean expansion,
BVP/Schur poles, minimal Weyl portal, projected form
identities, 40 literal two-face SU2 pair fixtures with
independent selected links and biased product orthogonality,
and higher-mode cancellation. Not a full 18-component
physical eigenvalue enclosure or continuous Wilson
equilibrium experiment. No Lean/Agda kernel check, CI,
master mutation or independent physical acceptance.
