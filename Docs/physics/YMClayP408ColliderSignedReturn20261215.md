# PM37–39 — original collider estimate and signed affine return BIDI

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry e7fb47a5.
Original owners: CarrierHiggsMassReceipt, CarrierVEVReceipt,
DrellYanStrictLogLinearSubspaceReceipt, CMSCoarseObservableContactBidiExact,
CoarseObservableFactorisationBidiExact, StandardModelHiggsCovariantComparisonLaw,
and PM34–36. Reopen actual source scripts
check_string369_cy_quotient_gram_higgs_kernel.py,
check_string369_higgs_right_hand_golden_gram_bidi.py,
check_string369_original_scalar_hessian_volume_bidi.py,
check_string369_joint_higgs_two_sector_ckm.py,
check_string369_gram_cycle_cms_bidi.py,
check_mg06_ym_higgs_colour_mass_gap_gate.py,
and original dashiQ 13tev.py (blob 2cfcaee685d6f72d58574df078b9f830c59941e3).
Prior mathematics: GLS, conditional covariance Schur complements, generalized
Hermitian eigenvalues, Feshbach/Schur, Walsh characters and finite product
expansion. Preserve Wilson/Luscher/Balaban, JMD, donor/reviewer and original
DASHI provenance. External CMS/ATLAS measurements retain collaboration
authorship. No collider claim imported as a pure-gauge theorem.
New applications: exact conditional innovation comparison of the frozen
CMS vector, quantitative determinant-direction obstruction on the previously
selected Higgs Gram/Hessian comparison, signed affine quotient return on
the actual original two-copy Wilson sign law.

## PM37. Original CMS estimate and backward conditional innovation

Use the original frozen 18-bin predictor p, measurements d and complete t44
Total uncertainty covariance C on precisely the original t43 bins. Source
logs/research/w3_frozen_3205d74_t43_comparison_20260513.json Git blob
0ec4f7351c3f50be7fa4bc2560e8b69629520c05 and
scripts/data/hepdata/ins2079374_Covariance_phistar_mass_50-76_over_mass_76-106_t44.csv
Git blob 79556079d808ab77bd48e8d4b23a100333569fc6.
CMS-SMP-20-003, HEPData ins2079374, t43/t44, publication DOI
10.1140/epjc/s10052-023-11631-7. Frozen baseline remains unchanged.

Let r=d-p. Reuse TRBD structural columns p and p*log(phiStar) as
LINEARIZED relative-response diagnostics in the raw covariance metric,
not as a derived physical correction, not the stricter nonlinear log
protocol. For B the first one or both columns, generalized least squares
has b=(B^T C^-1 B)^-1 B^T C^-1 r and r'=r-Bb.
Exact chi-square split ||r||_(C^-1)^2=||r'||_(C^-1)^2+||Bb||_(C^-1)^2.

Original: chi2 38.817344117296116, dof 18, reduced 2.156519117627562.
One fitted column: b=-0.00610496496316459, chi2 37.91413714364608,
dof 17, reduced 2.230243361390946.
Two fitted columns: b=(-0.005822132353801136,-0.0012305699998665012),
chi2 37.25824023374168, dof 16, reduced 2.328640014608855.
The removed fractions are small; neither correction improves reduced
chi-square. No assertion that a chosen fit direction is a theory law.

For an alternating train/test split T,H use L=C_HT C_TT^-1,
V=C_HH-L C_TH, y=r_H-L r_T, E=B_H-L B_T. This is the exact conditional
innovation metric, preserving the full original covariance rather than
treating correlated bins as independent. Training b uses only r_T,B_T,C_TT.
Then the original global corrected chi2 splits as
||r_T-B_T b||_(C_TT^-1)^2+||y-Eb||_(V^-1)^2.
Under the additional Gaussian linear observation model, prediction-error
covariance allowing training estimation is V+E(B_T^T C_TT^-1 B_T)^-1 E^T;
the raw same-metric test and this enlarged-metric diagnostic are distinct.

Zero-based even train, odd test:
baseline 23.78799329977713;
one column 23.517861460621646 (prediction-error metric 22.909012151573307);
two columns 23.126873209375336 (22.747404427138314).
Odd train, even test:
baseline 15.948456916883455;
one column 15.486011184004736 (15.399160923933321);
two columns 17.92222748952101 (16.64104274900578).
These are retrospective alternating checks on the same dataset, not
independent experimental validation or a pre-registered holdout. The
common normalization direction helps modestly, the additional slope
fails to generalize in one direction, and no predictor is promoted.

## PM38. Higgs mass: forward Gram versus backward actual pole

Original CarrierHiggsMassReceipt uses v=246.22 GeV as external input
and m0=phi*v/pi=126.81221680817514 GeV, with the k=4 identification
and phi correction hypotheses still unproved. Prior 369 scripts
already record the post-hoc candidate m0*D^(1/3)=125.06390101108865 GeV
using the selected polynomial quotient Gram
G2=[[1526/13471,1616/13471],[1616/13471,238495303/76582635]].
Let rho=G12/sqrt(G11*G22), D=1-rho^2.
Numerically rho=0.20197118286577154, D=0.959207641291801.
The measured CMS HIG-26-010 combination is 125.065 +/- 0.088 GeV,
official CMS news https://cms.cern/news/how-much-does-higgs-boson-weigh-cms-gives-its-most-precise-answer-yet .
Do not interpret agreement of the post-hoc candidate as a prediction.

Use the existing original_scalar_hessian_volume_bidi conditional
restricted source V=(x^2-1)^2+(y^2+z^2-1)^2+2y^2 z^2+x^2 z^2.
Its restricted stationary Hessian H0=diag(8,8,6) at (1,1,0).
The separate oriented completion G3=[[1,rho,0],[rho,1,0],[0,0,D]]
has determinant D^2. Inserting this selected metric in the restricted
Hessian is a conditional finite comparison, NOT an identified
physical CY kinetic/Hessian pair. Its exact generalized eigenvalues are
8/(1+rho), 8/(1-rho), 6/D. The generalized determinant
det(G3^-1 H0)=384/D^2. Thus if one fixes the common illustrative scale
so the zero-rho geometric mean of the THREE MASSES is m0, the nonzero
rho geometric mean goes UP to m0 D^(-1/3)=128.58497297615708 GeV.
Individual illustrative poles are 117.64095301547461,
121.34927597711787, 148.92751063364202 GeV, not a degenerate physical
Higgs triplet. C3/frame volume alone does not enforce isotropy.
Holding the comparison's original normalization and kinetic metric G3,
the desired DOWNWARD geometric-mean shift m0 D^(1/3) requires the
mass-square Hessian determinant to change from its original value by
a factor D^4=0.8465459166554973, approximately a 15.35% decrease.
This is an exact determinant requirement on this conditional comparison,
not a derivation of the physical Hessian, nor a sufficient pole constraint.

At the actual CMS central mass m=125.065, the required lowering from the
old scalar m0 is m0^2-m^2=440.08410680361703 GeV^2.
If only kinetic normalization changed, Z-1=(m0/m)^2-1=0.0281361136692102.
The measurement-only one-sigma square-mass window about m^2 is
[-22.003696,+22.019184] GeV^2. This is a backward target, not a
theory uncertainty or a fit of independent source parameters.

Reusing HR4 and the Higgs Feshbach source, in a correctly whitened
positive kinetic metric write the actual mass-square operator as
[[a,b*],[b,Dh]]. For t below the heavy block spectrum its exact
light scalar residual f(t)=a-t-b*(Dh-t)^-1 b has derivative
f'(t)=-1-b*(Dh-t)^-2 b<=-1. If the actual root t* and t0 are in
that same interval, |t*-t0|<=|f(t0)|. A bracket with opposite signs
supplies a root; no root assumed from a residual alone. A static Schur
estimate at t=0 differs from the physical pole by the resolvent return,
t b*Dh^-1(Dh-t)^-1 b. In particular a small residual of the ACTUAL
physical scalar operator at t0=m^2 would certify a pole near the
measurement independently of how many heavy modes were eliminated.
An independently constructed physical H,G, normalization, radiative
self-energy and pole acceptance are still open; the finite H0 is not
that source. SU3c gauge generators are Higgs-null in the original
check_mg06_ym_higgs_colour_mass_gap_gate.py (rank 7 electroweak
block, total nullity 9 in that finite comparison). Electroweak
Higgs loading cannot be imported as a pure color Yang-Mills gap.

Differential Higgs: original dashiQ 13tev.py is a data-shape MDL fit
with a flat reference, not a fresh SM generator prediction.
sm_higgs_covariant_comparison_law.py explicitly constructs adapter-level
observed vectors from summary statistics and uses fixture covariance
and theory values; those rows are not raw ATLAS observed bin contents.
No improvement of ATLAS differential Higgs prediction claimed. The
same conditional innovation calculation can be applied once raw bins,
correct covariances, independently predicted vectors and source
calibration are supplied together.

## PM39. BIDI return into the actual PM36 affine charge interaction

Use PM34–36's actual unordered raw-link pair measure. Fix any deterministic
cut of its even Walsh interaction rows. Expand only the outside rows in
the exact positive satisfied-constraint expansion, retaining both their
active and inactive factors. At fixed unordered pair and consistent
outside activation A x=b, choose a solution x0. The reference sign
measure on x0+ker A is uniform. Remaining cut rows still carry their
original exponential weights; no independent remaining-row assumption.
For any two remaining masks in the same quotient class modulo row(A),
their characters agree up to the exact phase (-1)^(H dot x0).
Combine all such signed coefficients BEFORE estimating them.
Constants cancel from the conditional normalized response.
Choose a character basis of the quotient F2^E/row(A); write its
independent uniform signs z_i. The full remaining law is proportional to
exp(sum_B g_B z_B), where z_B=product_(i in B) z_i and g_B includes
the actual phases and combined couplings. These may have either sign.
The quotient coordinate basis can be chosen after conditioning,
without asserting a computationally cheap or physically small basis.

Separate singleton fields t_i=tanh(g_{i}), absent fields zero, and
the remaining multi-coordinate rows with t_B=tanh(g_B).
The product reference expectation is mu(U)=product_(i in U)t_i,
including mu(empty)=1. The residual weight relative to that reference
is proportional to product_(B:|B|>1)(1+t_B z_B).
For a subset I of these residual rows write V_I=xor_(B in I)B and
v_I=product_(B in I)t_B. The actual positive conditional denominator is

 Zret=sum_I v_I mu(V_I)>0.

Then the exact conditional signed character return is

 E[z_U]=mu(U)+
   sum_I v_I mu(U xor V_I)(1-mu(U intersect V_I)^2)/Zret.   (PM39)

Proof: expand the product exactly, subtract the original reference
mean times the complete denominator, and use
mu(U)mu(V)=mu(U xor V)mu(U intersect V)^2.
This includes signed frustration and cycles. In particular every
combination with net charge disjoint from U, including V_I=empty,
cancels identically from the correction NUMERATOR before bounds.
Such combinations still contribute to Zret and cannot be dropped
from the actual normalization. A basis consisting of independent
remaining row charges (with no multisets after aggregation) yields
the exact product of signed tanh fields, not a geometrical count.
A rank-one example: on x1+x2=1, equal coefficients on chi_1 and chi_2
cancel exactly, regardless of their size. This is an affine control,
not a statement that physical Wilson charges cancel that way.

There is a sharper actual one-row backward acquisition probability:
in the full positive expansion condition on all other active/inactive
rows, with consistent outside affine system. For a nonzero interaction
J let v=exp(2|J|)-1. Adding a row independent modulo the outside span
halves its affine solution volume, giving activation probability
v/(v+2)=tanh |J|. For a dependent consistent row it is v/(v+1),
and for an inconsistent row it is zero. Thus for a specified target
charge absent from the outside span and present after this row is
added, its conditional admission is exactly tanh |J|, rather than
the larger raw satisfied-row activation cap 1-exp(-2|J|).
Do NOT multiply these probabilities on a path whose independence
can be destroyed by unrevealed rows.

Apply PM39 to the ACTUAL complete signed product
F=Delta W Delta K at fixed s, before dividing by the physical
denominator. Expand its restriction to the affine quotient as
F=sum_U f_U z_U, including all actual phases. Then

 E[F|unordered,A]=sum_U f_U mu(U)
 + [sum_(U,I) f_U v_I mu(U xor V_I)
        (1-mu(U intersect V_I)^2)]/Zret.

With the actual marginal of unordered pairs AND outside activations
(including the remaining-row conditional partition), average this
expression and integrate with denominator 8s(E_s+epsilon).
It equals the original PM18 last-passage log 2. This is a genuine
signed correction identity on the surviving source; it retains the
invariant part of PM32 and all original affine row phases.
No assumption of commutation with the earlier angular projection.
PM27 screening is retained only AFTER exact assembly, with its
old caps and mesh-first denominator.

A direct bound for a single character is obtained by replacing the
remaining terms in the numerator by their absolute values, leaving
the exact positive Zret. Alternatively keep the signed sum.
If a particular cut has small combined residual couplings,
Zret>=product_B(1-|t_B|)>0; this can bound its correction but does
not follow from microscopic regularity alone. The useful geometric
requirement is now an actual physically bounded signed return on
the surviving quotient charge, not positivity of every term or
a geometric mean of interaction magnitudes. As in the Higgs pole,
eliminating coordinates is not the same as paying their return.
As in CMS, the original metric/normalization must be retained.

No uniform estimate of the actual combined coefficients, residual
return, reference term or original physical integrated ratio is
established. Weak-coupling rank independence, small Zret correction,
and bounded normalized f_U are not assumed. L5.b/c OPEN, no new
compulsory criterion and no empirical or all-group promotion.
Both Clay flags false.

## Verification and scope

Local Python/SymPy/NumPy:
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python
scripts/check_ym_collider_signed_return.py --root <repo root>
uses original frozen t43 and t44 data. Local execution used reconstructed
exact numerical fields of the connector-fetched original files (not
byte-identical files); independent direct connector replay agreed with
all reported same-metric CMS numbers. Initial manual covariance
transcription failed baseline; corrected four entries from exact source
triangle and reran. 2207 checks PASS (mixed exact rational/symbolic and
floating consistency checks, 2196 with --skip-cms). Executed checker
Git blob 3a8188a8c599ef812a77036e767dddd3d976c104.
Checks include full covariance innovation identities, exact original
selected Higgs generalized determinant, rational quotient return
with positive signed factors, complete consumer Fourier products,
affine cancellation and rank-one scalar probability.
No continuous Wilson equilibrium test, independent Higgs source
prediction, Lean/Agda kernel replay, CI or master mutation.
