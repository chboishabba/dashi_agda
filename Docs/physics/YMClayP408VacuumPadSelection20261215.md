# GB12 — vacuum pinning versus joint late-pad selection on the original spectral metric

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry
debb26f6, PR #1589 mergeability false. Reuse TG68 BC5, TG116 WT7,
TG141–143, TG153–154, SY2/P.408 and GB11. Standard compact positive
transfer spectral calculus, Perron theory and finite Walsh characters
retain prior attribution; preserve JMD, Wilson/Luscher/Balaban,
donor and reviewer provenance. No new Clay gap theorem.

## 1. Exact fixed-cutoff selection and one-sided error

Let K be the actual positive injective compact transfer normalized
to simple Perron eigenvalue 1, lambda_0=1, lambda_1<1 at fixed finite
cutoff and spatial volume. Use actual b even, literal bounded
self-adjoint slice mark H, pads u,v and Z=Tr K^(2ell).
Define unnormalized weights
 w_ik=lambda_i^(2u+b) lambda_k^(2v+b)
      (lambda_i^b-lambda_k^b)^2 |H_ik|²;
 e_ik=lambda_i^(2u) lambda_k^(2v)
      (lambda_i^b-lambda_k^b)^4 |H_ik|².
Then D=sum w/Z, E=sum e/Z; equal-energy terms vanish.
Their ratio uses the actual common Z, which cancels, not a
new reference period. At fixed v and fixed cutoff take u>=u0
with finite reference sums. Assume V=sum_k w_0k(u0,v)>0.
The i=0 sums do not depend on u and
 sum_(i>0,k) w_ik(u,v) <= lambda_1^(2(u-u0)) sum_(i>0,k) w_ik(u0,v),
with the identical estimate for e_ik. Thus one-sided u->infty
at fixed v pins the left index to vacuum in the normalized
marked weights and E/D tends to the ratio of vacuum sums.
For nonconstant slice multiplication on the strictly positive
Perron state the vacuum column has some nonzero nonvacuum
component. General path marks need the actual nonzero overlap.
No uniform relative error follows in the changing cutoff/volume
calendar: both lambda_1 and the reference-sum/V ratio vary.
No use of the desired physical gap as a pinning premise.

If u=v=n grows simultaneously, define p_ik=lambda_i lambda_k,
c_ik=p_ik^b(lambda_i^b-lambda_k^b)^2 |H_ik|².
Then normalized weights are c_ik p_ik^(2n) / sum c p^(2n).
At fixed compact K with nonzero contrast the largest p_* on
c_ik>0 is attained and the maximizing pairs are finite:
above any positive product threshold both eigenvalues exceed
that threshold, hence only finitely many indices. The sum of
c p^(2n0) is finite on actual admitted reference pads. Dominated
convergence after dividing by p_*^(2(n-n0)) proves concentration
on those maximizing pairs, with weights proportional to c_ik.
The analogous E ratio follows by the same argument with the
finite reference acceleration sum (same active pairs). Thus
selection minimizes E_i+E_k among visible unequal-energy
pairs, not their difference and not necessarily a vacuum pair.
Equal-energy pairs have zero contrast even if otherwise dominant.

## 2. Explicit positive transfer with uniformly gapped vacuum but
##    collapsing joint-pad excitation contrast

Four states (x,y) in {+-1}², Haar-uniform Walsh functions
1,x,y,xy. Take eigenvalues 1,A,B,C with A=3/5,
B=A-epsilon, C=1/4 and 0<epsilon<=1/100. The stochastic
symmetric kernel is
 K((x,y),(x',y'))=[1+A xx'+B yy'+C xx' yy']/4.
All entries strictly positive (minimum >=1/80), all
eigenvalues positive, vacuum gap in unit time at least
-log(3/5)>0. This is an abstract finite transfer control,
not the actual compact-simple Wilson action or a physical
counterexample to Clay.
Take H multiplication by xy, which exchanges the vacuum and
xy, and exchanges x and y. No other nonzero entries. With
equal pads n the unnormalized velocity contributions are
 D_vac=2 C^(2n+b)(1-C^b)^2,
 D_exc=2 (AB)^(2n+b)(A^b-B^b)^2.
For epsilon>0, AB>C. Consequently at fixed epsilon the
joint-pad weights eventually favor the two excited transitions,
although the vacuum itself is simple and positive and the
mark has nonzero vacuum overlap. The exact quotient is
 E/D = theta (1-C^b)^2/C^b
       +(1-theta)(A^b-B^b)^2/(AB)^b,
 theta=D_vac/(D_vac+D_exc).
On epsilon=1/(100n), n>=1, b=2, theta tends to zero
exponentially up to polynomial factors, while the excited
ratio is O(n^-2). Therefore E/D tends to zero even with a
common positive vacuum gap and a fixed physical contrast time
in this finite transfer family. No implication from a true
vacuum gap to arbitrary joint-pad periodic relative floors.
At fixed epsilon the late limit is positive, but can be
arbitrarily small as epsilon decreases. At epsilon=0 the
excited contrast vanishes and the vacuum contribution is the
only visible one; no interchange of those limits.

## 3. Actual physical vacuum receiver, not another mandatory gate

If an admitted same-H vacuum two-point measure mu_w is already
obtained through the actual ordered continuum/volume/phase
correspondence, put nu_w=(1-exp(-2h E))² mu_w and weight it by
exp(-t E) for the vacuum-pinned late contrast. Then the exact
ratio for that normalized measure is the average of
4 sinh²(h E), whenever the earlier acceleration moment is
finite. It is at least 4 sinh²(h E_*) times the normalized
weight in [E_*,infty). In particular a common positive share
m_G at a common E_*>0 suffices on the admitted late witness.
A nonzero share at finite cutoff alone does not suffice.
The inequality sinh² x>=x² gives the corresponding moment
bound (2h)^2 average E². To deduce a common gap for the whole
vacuum complement still requires the original dense-word and
same-H receiver and all ordered-limit guards. If the measure
has positive mass arbitrarily near zero, late exponential
tilting favors that region; the original SY2/TB2 reference
tail estimate then yields the backward small ratio, not a
positive forward floor.

Do not insert a one-sided fixed-mesh limit into the mesh-first
P.408 calendar or infer a vacuum-pinning estimate from isotropy.
The original P.408 folded pair law retains both orientations,
and its existing backward lower band/reference cap is the
appropriate target. A valid gap producer may bypass the
stronger all-pairs relative bound by the existing direct
physical exclusion. Do not add thermal vacuum purification
as a mandatory independent task. B2/L5 remains the sole
selected dynamical theorem; same-family existence, group and
formal verification obligations unchanged. Both flags false.

## Verification

OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python
scripts/check_ym_vacuum_pad_selection.py:
1104 exact rational assertions PASS, executed blob
2856b549b47547a9aba1cd8657e42a55a5324d99.
Eight positive four-state transfer fixtures, three contrast
lengths and actual equal/one-sided weight and acceleration
checks. Decimal displays only after exact arithmetic.
No continuous Wilson qualification, kernel, CI or new physical
coercivity estimate.
