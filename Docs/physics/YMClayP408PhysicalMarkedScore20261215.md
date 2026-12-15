# Actual BC5 marked response: displaced cuts and full spatial-score pressure

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry #1589 fefdb1543e8d25bc54ec1df0abaf7035873322f0.
Use [TG68 BC5 and TG37–39](YMClayP408RetainedBridgeAmplification20261210.md),
[TG143 TB2–3](YMClayP408TerminalBandCut20261214.md),
[TG177](YMClayP408OuterShellResummation20261214.md),
[TG127](YMClayP408ShiftedScore20261214.md),
[CA1–6](YMClayP408CollectiveShapeAbsorption20261215.md),
and [authoritative cut](../roadmaps/YMClayP408CurrentCompletionCut20261215.md).
Do NOT develop the local staple expansion further here.
The new deduction is a score insertion bound for the actual
physical signed marked amplitudes and their displaced cuts,
not arbitrary tests on the retained marginal.
Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI
10.1007/BF01614090; standard spectral calculus, positive
operator order, compact transfer, Cauchy and convexity.
Preserve Bałaban, JMD, donor, meta-introspector and reviewer
provenance under Docs/SourceAttributionPolicy.md.
No new dynamical criterion or mass-gap claim.

## PM1. Actual original physical velocity and its translated cuts

Fix the original finite periodic positive injective Wilson
transfer K_s on the admitted gauge-invariant Hilbert space.
Take the literal mark kernel H of width w, with its reflected
adjoint, and use b even, u,v>=1, L=u+v+2b+w, N=2L,
Z=Tr K_s^N. Write

    I_t=K_s^t H K_s^(L-w-t)/sqrt(Z),
    p=u+b/2,
    X_l=I_(p+l)-I_(p+b+l),
    Y_l=I_(u+l)-2I_(u+b+l)+I_(u+2b+l).

For l=0 write X,Y. Thus D=||X||_HS², E=||Y||_HS²
are TG68's exact BC5 quantities. For several admitted
orientations take their direct sum throughout. All shifts
must leave the corresponding pads nonnegative, positive
when used for a score in a blank or to shorten a half pad.
The original clock and Z are held fixed.

In the original joint eigenpair coordinates write
omega=log(lambda_i/lambda_j). Then

    (X_l)_ij=exp(l omega) X_ij,
    (Y_l)_ij=exp(l omega) Y_ij,
    Y_ij=(exp(-b omega/2)-exp(b omega/2)) X_ij.

In particular X_(-b/2)-X_(b/2)=Y and for every shift with
both placements admitted, <X_l,X_-l>=D exactly.
This is the same original D, not a shorter-period ratio.

For |l|<=b/2, alpha=2|l|/b<=1, use convexity of exp on
the segment from 0 to (b/2)|omega| to obtain

    |exp(l omega)-1|
       <=alpha (exp((b/2)|omega|)-1)
       <=alpha |exp(b omega/2)-exp(-b omega/2)|.

This also covers negative l omega by 1-exp(-x)<=exp(x)-1.
Consequently, with D>0, R=E/D, x_l=X_l/sqrt(D), x=x_0,

    ||x_l-x||<=alpha sqrt(R),       ||x_l||<=1+alpha sqrt(R).
                                                               (PM1)

No raw mark norm, calibration cap or spectral truncation
appears. The endpoint isometry of TG68 maps each X_l
to the actual conditional velocity on the common
two-cut law pi=K^L(x,y)^2 dm(x)dm(y)/Z. For a complex
mark use the absolute square. In particular when x_l
is nonzero the probability tilt with density
|x_l|²/||x_l||² in this representation has total variation
distance at most 2 alpha sqrt(R) from the central tilt:
normalize the two L² vectors and apply Cauchy to their
difference and sum. This uses the actual physical marked
weight, not the arbitrary test of CA7.

## PM2. Actual raw score insertion in a displaced blank

Let A be the complete spatial score on a single original
time slice, i.e. the sum of its normalized Wilson traces.
The spatial coupling on every slice is s; introduce a
single-slice variation s_l at the actual slice l, with
the literal raw marks held fixed. In the complete original
ring the reflected partner of the first mark starts at
time 2L-(t+w) for a first mark starting at t. Shift both
cuts from (0,L) to (l,L+l), keeping the two original marked
supports FIXED. If this lies strictly in the two blanks,
the forward and reverse half amplitudes are X_-l and X_l.
This follows by ordinary cyclic trace multiplication;
the first left blank loses l rows and the reverse left
blank gains l. Keep the complete gauge-integrated Wilson
transfer and temporal closure. Multiplication by A at
the new cut is the original spatial slice insertion; for
the other cut it is right multiplication.

Let Abar=E_period A (same at all slices on the uniform
original law), B=A-Abar. Then for the ACTUAL original
marked product D, not D_l, the exact single-slice tangent is

    d_(s_l) D = Re <X_l, B X_-l>.                 (PM2)

There is no implicit new normalization or factor N.
Indeed each raw placement pair is a cyclic trace with
A inserted at slice l; regrouping the original powers
gives the displayed pairing. The derivative of the
common partition subtracts Abar D since
<X_l,X_-l>=D. The same argument holds for E with Y_l
and Y_-l when their actual blanks admit the cut.
Thus the single-slice derivative of E/D is exactly
the E pairing minus R times the D pairing, divided
by D. All moving conditional mark contributions for
these slice insertions are included by differentiating
the ORIGINAL raw marked products. Do not equate this
with differentiation of one marginal likelihood only.
The raw contact slice derivatives outside the cut guard
remain in the full TG177/SC2 identity.

In particular (PM1) yields the actual relative budget

    |d_(s_l)D-d_(s_0)D|/D
       <=alpha sqrt(R) (||B x_-l||+||B x||).       (PM3)

The same B acts on all amplitudes and their reflected
orientations. If the chosen score is a single normalized
trace or a bounded combination, its centered sup norm
may be used, giving alpha sqrt(R) ||B|| (2+alpha sqrt(R)).
For the full slice A, do not use a per-plaquette bound
as a bound on the complete sum. Equation PM3 requires
its actual weighted norms, which are bounded next by
a finite-period pressure envelope. At the central cut
the E pairing divided by D is <y,B y> with y=Y/sqrt(D)
and ||y||²=R. In particular it costs at most
sqrt(R)||B y||, without ever dividing by E.

## PM3. Actual finite-period pressure envelope for the entire slice score

Use the literal unnormalized K_s=exp(sA/2) K_0 exp(sA/2).
Any overall Wilson constant is harmless if retained
consistently in the pressure and centered score.
For this same N set

    psi_N(s)=(1/N) log Tr K_s^N,
    T=exp(-psi_N(s)) K_s,
    B=A-psi_N'(s).

The identity psi_N'(s)=Abar follows by differentiating
the actual original normalized periodic trace, or from
the original uniform spatial-coupling derivative. Convexity
follows from that Gibbs trace and the variance of the
full score. T is used only as an algebraic scalar
normalization, not a different physical transfer or
clock. Tr T^N=1. For h>0 with both s±h admitted put

    c_±=psi_N(s±h)-psi_N(s)∓h psi_N'(s) >=0.

For any of the actual padded vectors z=x_l or y_l
(or their signed combinations), shorten its left pad
by half a row, writing z=T^(1/2) z^sharp in HS.
There is no inverse on an arbitrary vector. On the
positive spectral support the explicit quantity is

    M_L(z)=||z^sharp||²
          = exp(psi_N(s)) Tr(z* K_s^(-1) z).

Interpret the trace by the actual padded kernel
formula, with one fewer integer left row in the
squared norm. It is finite when the positive pad
guard holds and uses the original partition Z.
Define M_R analogously at the right pad.

The exact operator norm identity and positive trace bound
are

    ||exp(±h A/2) T^(1/2)||op²
      = exp(-psi_N(s)) ||K_(s±h)||op
      <= exp(psi_N(s±h)-psi_N(s)).

No commutation of A,K, or physical energy projections is
needed. Therefore

    ||exp(±h B/2) z||² <= exp(c_±) M_L(z).

The scalar inequality exp(v)+exp(-v)-2>=v² applied by
spectral calculus to B gives the full vector score estimate

    ||B z||² <= [(exp(c_+)+exp(c_-)) M_L(z)
                        -2||z||²]/h².             (PM4)

The right version is identical. This is an actual
finite-cutoff bound on the complete spatial score acting
on the actual physical padded marked vector, including
its transitions to all other states. It avoids a raw mark
cap, an eigenfunction fourth moment, counting spectral
states, and any stationary substitution for the periodic
law. The nonnegative bracket is a difference of normalized
quantities; do not estimate its terms in different
measures. All c_± and M_L use the same original source.

Combining PM3 and PM4 pays the actual bounded-score
displacement and gives a pressure-controlled bound
for the complete slice. It DOES NOT establish a
physical-scale bound on the displayed bracket:
M_L is an actual absolute-energy shortened-pad moment,
not a relative-energy moment. Neither the same-period
F_* nor the local BA93 moment estimates imply its needed
rate, or uniform pressure chords. No unconditional
uniformity inferred; in particular the large additive
vacuum score cancels but extensive curvature remains.

## PM4. Use the original late witness, not arbitrary W

In the admitted TB2 folded representation let
y=e^(-b|omega|), rho_X=|X_ij|²/D with both orientations,
D=int (1+y^J)y^j dA_*, F_*=int dA_*.
For any fixed integer k>=0 and admitted |l|<=k b/2,
use 0<v0<r for the actual slow spectral witness
D>=c_w r^j. Splitting at v0 gives

    ||x_l-x||²
      <= (v0^(-k/2)-1)² + 2 v0^(j-k) F_*/D,
    ||Y_l||²/D
      <= f(v0) v0^(-k) + 2 v0^(j-k-1) F_*/D,
    f(y)=(1-y)²/y.                              (PM5)

Indeed on y>=v0 use |exp(l omega)-1|<=v0^(-k/2)-1
and exp(2l omega)<=v0^(-k). On y<v0 the former
squared is <=y^(-k), the latter <=y^(-k) and f<=1/y.
Use the TB2 weight 1+y^J<=2 and j>=k+1.
No absolute-energy cap is used here. The tail terms
are o(1) on the actual ordered-limit witness for fixed k.
When the top visible spectral support reaches one, this
gives vanishing relative displacement and acceleration
through every FIXED physical cut displacement (take
v0 arbitrarily close to one after the late limit).
For the general hypothetical very slow band, retain
the explicit common threshold v0<r and the finite k.
Neither assertion permits taking k growing with j
without new control. This is a quantitative restriction
on the actual marked weight from the backward edge,
not a theorem on arbitrary tests.

Together PM2–5 cover the finite physical shifts of
the actual score cut with a witness-relative denominator.
One cannot infer the favorable sign of the complete
retained score even at the central cut from these upper
estimates. Nor can one infer a vanishing response along
the whole restoration from slow concentration at the
isotropic endpoint. The remaining complete signed
interaction must still be controlled in the original
physical norm. Do not insert a uniform-pressure or
absolute-occupation bound as a proved premise.

## PM5. Additional actual low-absolute-energy bound without m4

On the separate finite-volume Perron representation of
TG37 let psi=log ||K_s||, T_0=K_s exp(-psi), and P_g be
the spectral subspace with T_0>=exp(-g). The original
operator order T_0>=exp(-g) P_g gives

    P_g exp(±h(A-psi')) P_g
       <= exp(g+psi(s±h)-psi(s)∓h psi') P_g.

To see it, sandwich the order by exp(±hA/2) and use
the norm identity for the perturbed K. The nonzero norms
of exp(±hA/2)P_g and its adjoint agree. Jensen on each
unit vector in P_g gives the compressed score bound

    ||P_g (A-psi') P_g||
      <= [g+max(psi(s+h)-psi(s)-h psi',
                psi(s-h)-psi(s)+h psi')]/h.

The same cosh bound as PM4 also controls the full vector
(A-psi')P_g, not just its compression. At a differentiable
positive eigenbranch with relative energy g=-log(lambda),
TG37 gives g'=-(<A>_state-psi'), so if psi''<=M on the
step interval, |g'|<=g/h+M h/2. When h=sqrt(2g/M)
is admitted this is <=sqrt(2g M), removing the eigenstate
fourth-moment factor in that finite-difference bound.
It does not establish a mesh-uniform pressure curvature.
This is a stationary eigenbranch statement, NOT a
thermal relative-energy band replacement in PM1–4.
No claim of a physical continuation to isotropy.

## PM6. Verification and exact disposition

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
Python/SymPy [checker](../../scripts/check_ym_bc5_physical_score.py):
1515 exact rational assertions PASS on 24 positive four-state
transfer fixtures, actual four-placement raw score traces,
unequal pads, all half-cell shifts, left/right pressure
inequalities and the acceleration score pressure inequality,
and 63 scalar gapless cell controls.
Initial fixture failed entrywise positivity after changing
one eigenvalue; repaired the product-chain spectrum by
setting its fourth eigenvalue to the product of the two
nontrivial factors, then reran all checks. Executed Git blob
8181d002b7e86a8095ad287438b9d56b2f0d271f matches committed
checker at 53d65eb3 and fetched bytes. PM4's longer-shift
folded estimate and PM5 are analytical, not separately
continuous numerically tested. [Lean scalar receiver]
(../../Artifacts/ym-terminal-frontier/PhysicalMarkedScore.lean)
source-written, no kernel replay. No continuous 4D
Wilson integration, CI, master mutation or independent
acceptance.

The new bound uses the actual physical W and full spatial
slice score; CA7's arbitrary-test obstruction is not being
used as a proof condition. Existing local staple and
private response results remain unchanged. This is
partial progress on the marked response itself, not
the missing favorable sign or a proof of uniformity.
B2/L5.b/c OPEN; no new mandatory gate, both Clay flags false.


## PM7–8. Exact even signed cut response and full folded tail

Continuation at 3724c7fa; reuse TG143 TB2, TG127 SC7 and TG177 OS4.
On the PM1 physical HS carrier let L act by log(lambda_i/lambda_j).
Use x=X/sqrt(D), y=Y/sqrt(D), R=||y||², and for |l|<=b/2 let
alpha=2|l|/b, U=(x_l+x_-l)/2-x, V=(x_l-x_-l)/2.
These are literal padded signed combinations. With B the complete
self-adjoint centered score and q_l=Re<x_l,B x_-l>,

    q_l=q_-l,
    q_l-q_0=2 Re<U,Bx>+<U,BU>-<V,BV>.                (PM7)

The odd terms cancel before a norm is taken. In spectral coordinates
U=(cosh(l L)-I)x, V=sinh(l L)x. At l=b/2, V=-y/2, so the final signed
term is exactly minus one quarter of the original central acceleration
score, not an independent approximation.

Write m2=int f(y0)^2 d rho for the original normalized folded TB2
measure (y0 is the scalar folded coordinate, distinct from y above).
By cosh(alpha t)-1<=alpha²(cosh t-1)<=alpha² sinh²(t)/2
and |sinh(alpha t)|<=alpha |sinh t|,

    ||U||² <= alpha^4 m2/64,   ||V||² <= alpha² R/4.
    m2 <= f(v0)^2 + 2 v0^(j-2) F_*/D, j>=2.          (PM8)

For the last bound split at v0 and use f(y0)^2<=y0^(-2).
For the same late witness v0<r the extra term tends to zero. This
pays the full folded second moment at the admitted ordered-limit
scope, without an absolute-energy hypothesis or a discarded band.
The actual signed score difference has the bound

    |q_l-q_0| <= 2||Bx||||U||+||BU||||U||+||BV||||V||.

For a bounded score this is at most
||B||[alpha² sqrt(m2)/4+alpha^4 m2/64+alpha² R/4].
For a full spatial score do not insert a mesh-independent ||B||;
PM4 applies to the padded combinations on their actual guard, but
their physical-scale weighted bounds remain unpaid. In particular
this is quadratic in a small relative spectral width for bounded
score on the admitted slow calendar, not a proof of uniform signed
restoration. PM7 is exact on the original mark and leaves all
contacts outside the blank guard in TG177/SC2.

## PM9. Restoration countercontrol with a fixed mark and small score

Strengthen the existing abstract TG177/PM6 controls specifically
against attempts to infer a favourable sign from uniform score
bounds, shortened-pad control and a gapped anchor.

Let a=1/n, 0<d<=1, e=a*d/2, s in [0,1], t=exp(a*(s-1)),
and K_s=[[t,e],[e,1/t]]. This is a strictly positive-entry
positive definite transfer (det=1-e²), with the exact PM3 path
K_s=exp(s A/2)K_0 exp(s A/2), A=a diag(1,-1).
The fixed literal multiplication mark H=diag(1,-1) has a nonzero
offdiagonal in the eigenbasis since e>0. Use both orientations,
any admitted original pads, and the common periodic normalization.

With lambda+>lambda->0 its entire velocity support is the two
offdiagonal entries. Hence for any even b,

    E/D = (tr K_s^b)^2/(det K_s)^b - 4
        = (1-(lambda-/lambda+)^b)^2/(lambda-/lambda+)^b.

The determinant is fixed while the trace strictly decreases to 2
on [0,1]; thus the eigenvalue ratio increases and E/D strictly
decreases. This is an actual fixed-mark positive transfer path,
not a choice of arbitrary score test. The finite-period centered
score satisfies ||B||<=2a at every N and s. For T of PM3,
||T^(-1)||<=2^(1/N)*lambda+/lambda-, so all actual shortened
moments are bounded by that factor times ||z||². On each fixed
positive physical period N a, this factor is 1+O(a), uniformly
in d and s. Pressure chords obey c_±<=2a h by |psi_N'|<=a,
also for all real s where this model is defined. With h=1/a,
PM4 itself is O(a²)||z||² uniformly on the path; direct B gives
the same scale without needing an extended chord.

At b=2n and fixed d>0 the actual positive continuum gap of this
finite-dimensional model is
lim (log(lambda+/lambda-))/a = 2 sqrt((1-s)^2+d²/4).
The anchor is >=2, the endpoint is d, and the endpoint E/D tends
to 4 sinh²(d). For fixed d>0 the normalized marked amplitude at
each finite physical period has a nonzero limit (K_s powers
converge to the exponential of [[s-1,d/2],[d/2,1-s]], and H
has nonzero transition). Thus this is not just a vanishing
denominator example: the uniform abstract controls permit an
arbitrarily small positive visible rate as d varies. This does
not exhibit an accumulation within one fixed compact-simple
Wilson theory and is NOT a Wilson counterexample.

Therefore even paying a uniform PM3/4 score envelope is not
sufficient to pay the signed crossing. A genuinely Wilson
collective dynamical input is necessary; do not spend a further
round trying to deduce the sign from abstract pressure alone.
Retain the existing SC7 signed crossing and B2/L5 OR routes.

Local Python/SymPy [checker](../../scripts/check_ym_marked_even_restoration.py)
2040 exact assertions PASS, executed Git blob
930a0d1ee8970fd73244ee1f920ced60889c236d. Rational transfer
samples, both marked placements, exact trace quotient and monotonic
restoration, full folded second moment and signed even pair.
The continuum limit of the two-state control and pressure
bounds are analytical; not continuous Wilson integration.
During byte-check a mixed normalized/unnormalized assertion was
caught; restored the consistent unnormalized assertion and reran
the exact published checker. Lean scalar ring identity appended
to existing PM owner, kernel unchecked. B2/L5 remains OPEN;
both Clay flags false.


## PM10. Direction-compensated full nonlinear Wilson stress

Continuation at a6461483. Reuse original
YMClayTerminalCenteredStapleWard20261207.md P.46 (A.1–2 and B.1),
BA65/93, CA1–6, PM1–9, RP7–11 and TG177/TG143.
Classical compact Haar integration by parts, representation Casimir
and original Wilson action are prior art. Heatbath sampling follows
the original SU2 conditional exponential law (Creutz; Kennedy and
Pendleton, DOI 10.1016/0370-2693(85)91632-6, already credited in P.44).
New source-specific calculation: direction-compensated whole-lattice
signed Ward response. Not another local saddle expansion, no claim
that the relative staple Ward identity itself is new.

Use unit quaternion metric on SU2, unscaled Haar derivatives
and full original periodic S=sum_p c_p(1-t_p), c_p=s for spatial
and beta for temporal. At a nonaliased link e write r_e=sum_p c_p v_ep
where all six oriented staples v_ep are unit quaternions in the
literal link frame t_p=U_e dot v_ep. Set B_e=sum_p c_p (4s+2beta
on a spatial link, 6beta on a temporal one), z_e=U_e dot r_e,
X_e=B_e-z_e, P_e=sum_(p<q)c_p c_q(1-v_ep dot v_eq).
All fields are gauge invariant scalars after contraction.

Exactly, |r_e|²=B_e²-2P_e, |grad_e S|²=|r_e|²-z_e²,
Delta_e S=3z_e. For h_e=|grad_e S|²-Delta_e S, P.46 in
unscaled weighted-star coordinates reads

    Q_e=X_e²+2P_e=(2B_e+3)X_e-3B_e-h_e.           (PM10a)

There is no large-beta or aligned-staple assumption. Further

    0<=Q_e<=2B_e X_e,   0<=Q_e/(2B_e+3)<=X_e.   (PM10b)

Indeed |r_e|²>=z_e² implies 2P_e<=2B_e X_e-X_e².
On BA65/93's strong path, X_e is the sum of the six actual
weighted incident deficits. All fixed Lp norms of X_e and
Q_e/(2B_e+3) are bounded independently of volume and coupling.
The isolated X_e²/(2B_e+3) term is O_p(beta^-1) for s>=sqrt(beta).
This is a pointwise budget on the full relative-staple interaction,
not a physical estimate on its extensive centered covariance.

Let u(t) be arbitrary deterministic real periodic slice weights.
For spatial links at t put a_e=u(t); for temporal links from
t to t+1 put a_e=-(u(t)+u(t+1))/2. Choose w_e=a_e/(2B_e+3).
The original plaquette incidence gives sum_(e in p) a_e=4u(t)
for spatial p at t, and zero for every temporal p. Thus summing
PM10a gives the pointwise full nonlinear cancellation

    4s sum_(p spatial) u(t_p)(1-t_p)
      = sum_e w_e(Q_e+h_e+3B_e).                (PM10c)

This works throughout s>0, not merely at s=beta. For comparison,
the uncompensated choice a_e gives Delta_a S=12s A_u, where
A_u=sum_(p spatial)u(t_p)t_p; the compensated choice is applied
to the full nonlinear Ward identity, NOT to Delta S alone.
For a guarded single slice the weighted force-square expression
sum_e a_e |grad_e S|² has only spatial links on that slice and
temporal links in its two adjoining intervals. In the expansion
into original staple gradients all single-face temporal squares
cancel; the single-face spatial term is 4s² sum u(1-t_p²),
and every actual pair product is retained. PM10c absorbs also
the linear contributions of the full pair dispersion, with
the exact different star strengths in both directions.

The two Haar integrations by parts give E[h_e W]=E[Delta_e W]
for any smooth real W, and E h_e=0, on the complete original
periodic law. No factorization or stationarity substitution.
Define K_u=sum_e w_e Q_e. Taking the connected marked pairing
of PM10c yields

    4s Cov(W,A_u) =
       -Cov(W,K_u)-E[sum_e w_e Delta_e W].       (PM10d)

The deterministic 3B_e term cancels. In particular for a blank
slice guard with all weighted links outside the mark supports
the last term is exactly zero. For a single spatial loop
representation with Casimir c_R and each link traversed once,
Delta_e mark=-c_R mark on its link inventory. For sums of same
representation and same-length loops the total spatial Laplacian
is -c_R ell times the mark. With u=1, two disjoint separated
slice marks of this class have total compensated Laplacian
-c W, c=2 c_R ell/(2B_spatial+3), the same for each actual
placement of the BC5 second and fourth signed differences.
Constants c_R=3 and 8 for fundamental and adjoint SU2.
This statement covers real same-length single-loop slice marks,
not arbitrary repeated links or temporally extended words.
For other words keep the literal Delta_w W term.

## PM11. Original signed ratio, actual endpoint and scope

Let W_D,W_E be the original raw signed products at the literal
periodic BC5 placements, with means D,E; all normalization is
one original law. For constant u=1, d_s D=Cov(W_D,A_u), and
similarly E. On D>0 set R=E/D and W_R=W_E-R W_D at the
instantaneous coupling. E W_R=0. In the homogeneous slice
mark scope above the full contact term cancels from the ratio:

    d_s R = - Cov(W_R,K_1)/(4s D).              (PM11)

The same conclusion holds for a blank-slice source variation
on its guard without a homogeneous-loop assumption. Here
d_s denotes the full spatial derivative when u=1 and the
literal direction of the coupling variation for other u;
the scalar R in W_R is held fixed in the covariance.
The reduction retains all signed cross interactions, the
full original non-Abelian exterior, and the original score
normalization. For Q-localized marks from RP10–11, either use
the raw original marks in this identity or transport the exact
joint pairing using the established relative error bounds.
Do not apply a Haar Laplacian to a merely measurable conditional
mark as if it were the original loop.

This identifies an exact nonlinear interaction for the
existing L5 response. It does NOT bound its signed expectation
on the hypothetical slow physical witness. The per-row PM10b
bound cannot be summed as a physical relative estimate.
No positive per-G constant, favourable sign on a crossing
strip, or uniform continuum bound proved. A strict ratio
barrier needs the actual signed covariance (and an admitted
anchor if using restoration); direct isotropic P.408 remains
an OR route. No new compulsory theorem. Both Clay flags false.

## PM12. Executed original continuous finite-lattice diagnostic

Local Python/NumPy checker
[check_ym_directional_force_response.py](../../scripts/check_ym_directional_force_response.py).
Final exact-run blob 3d7bea80731b881ead800d18a43684d76d85aa3f:
40,000 exact assertions and 145 floating field checks, all pass.
Includes complete 4D periodic link/plaquette incidence, arbitrary
slice weights by linearity, Q8 noncommuting Casimir jets and
weighted star identities; full continuous noncommuting field
force/gradient checks, gauge invariance, actual connected force
split and all temporal linear cancellation. Maximum floating
central difference gradient error 1.922e-9; not an enclosure.

A genuinely interacting periodic four-dimensional continuous
SU2 diagnostic was executed at s=beta=2.4, not a synthetic
positive transfer. The eight direction/parity update classes
are nonincident; each heatbath update uses the original
six-staple conditional Haar density with rejection sampling.
No plaquette independence or gauge-fixed approximation.
The 16 x 4^3 direct signed-product diagnostic used 400 burn
sweeps, 900 samples, b=2 and central lag 5, seed 408.
Mean spatial trace 0.6334612 and normalized force difference
0.6336081, descriptive block errors 0.0002536 and 0.0006954.
Fundamental D estimate -2.4063e-5 (block SE 8.1655e-6);
adjoint -3.5266e-5 (SE 1.5243e-5). The noisy negative D
estimates cannot be interpreted as physical ratios.

The 12 x 4^3 reflected half-bridge diagnostic uses literal
fixed boundary spatial slices, u=v=1, b=2, two independent
inner chains per retained boundary, 24 outer boundaries,
50 inner burn and 80 retained sweeps per chain. Cross-products
of the estimated conditional means avoid the squared noisy
mean bias under exact independent stationary inner sampling;
finite burn/mixing not certified. Fundamental D estimate
-1.0397e-5, adjoint -1.5761e-5; descriptive outer block SE
8.0933e-6 and 1.3974e-5. Thus neither numerical route resolved
the positive denominator. No ratio/sign/rate is reported,
and no confidence coverage inferred from these descriptive
block errors. Initial complete diagnostics ran on blob
440a22922d598cb8d7f138916d4c13d6d8ac7c1f; final source
adds deterministic checks without changing the diagnostic
kernels. Final direct diagnostic replay reproduced the
reported values. These are finite non-certified numerical
experiments, not continuous equilibrium verification in
the mathematical sense or a uniform continuum estimate.
Preserve the failed diagnostic rather than promoting it.
Scalar Lean algebra source appended, kernel unchecked.
No CI/master mutation or independent acceptance.


## PM13. Exact original-colour moving-mark and midpoint integration

Continue PM10–12 at d9c7c71e. Reuse original nonincident colour
conditioning, P.44, P.46, CA6 and TG177. Standard SU2 one-link
conditional Haar moments, Bessel identities, Rao–Blackwellization
and differentiation of a normalized conditional law are prior
mathematics. Retain original Wilson/Balaban, JMD, donor and
reviewer provenance. This is an exact source evaluation method
for the existing response, not an additional required theorem.

Fix ONE spatial direction and parity colour C. Every plaquette
contains at most one C link, and the full original conditional
law given the exterior is a product of literal six-staple
densities proportional to exp(U_e dot r_e). Each conditional
spatial slice mark f_t=E[H_t|outside C] depends only on the
exterior, and f_t'=Cov(H_t,A|outside C) is its complete moving
derivative; retain the temporal staples in r_e. For separated
distinct slices t,t+k their C links are disjoint, so
E[H_t H_(t+k)|outside C]=f_t f_(t+k) exactly. No assertion
of independence of the exterior or of different colours.
For N=2L, L>2b and even b, let C(k) be the original
time-averaged two-point function (not necessarily centered;
the constant cancels). The actual midpoint D uses weights
(0,1,-2,1,0), E uses (1,-4,6,-4,1) at L+jb, j=-2..2.
Conditional evaluation of their same signed products gives
F_D,F_E, with exactly E F_D=D, E F_E=E. The complete spatial
derivative is Cov(F,A_C)+E F', A_C=E[A|outside C]; F' uses
both moving factors f'_t f_(t+k)+f_t f'_(t+k). In particular,
R'= [Cov(F_E-R F_D,A_C)+E(F_E'-R F_D')]/D at D>0,
with the original instantaneous R held fixed. This is the
same PM11 response by conditioning the original law, not
an estimate of its favourable sign.

For a literal plaquette trace x=U dot v with unit exterior
staple v, let t=|r|, n=r/t, z=n dot v, m=I2(t)/I1(t),
q=m/t. Then E[x]=m z, E[x^2]=q+(1-4q)z^2 and the adjoint
normalized trace mean is (4 E[x^2]-1)/3. For r'=r_s
the four spatial staples, t'=n dot r', z'=(r' dot v-z t')/t,
m'=1-3m/t-m^2 as a derivative with respect to t, q'=(m'-q)/t.
Thus the coupling derivatives are explicit including the
angular term. At r=0 use E[x]=0, E[x^2]=1/4, coupling
derivatives r' dot v/4 and 0. These are exact analytic
conditional expectations, numerical Bessel evaluation is
not a rigorous enclosure. In particular no need to sample
the eliminated colour or discard its moving score contacts.

For any fixed colour conditional product W_C=E[W|outside C],
Var(W_C)<=Var(W). For the average of the six spatial colour
estimators Var(mean_C W_C)<=mean_C Var(W_C)<=Var(W) by
pointwise Jensen on the centered estimators. No independence
of the six estimators is assumed. This is a variance bound
under the exact original equilibrium law, not a bound on
the autocorrelation time or the Monte Carlo error of the
ratio/derivative. For the latter use full conditional score
and moving mark formula, not a product of separately
averaged colours.

PM12's direct lag-five diagnostic was NOT the BC5 periodic
midpoint on N=16. Its force identity remains valid but its
D/E columns were signed correlation proxies only. The
reflected bridge diagnostic used the correct midpoint.
Correct that description here; retain both original records.

Local checker scripts/check_ym_marked_conditional_response.py
blob 7cfa3ca36f95c1e9f83b61faaec9689d9a43176e, executed
206 continuous one-link quadrature / full-field checks,
maximum reported quadrature/finite-difference discrepancy
4.673e-11 (not interval verified); tests zero staple,
transverse angular derivative, original exterior invariance,
all six spatial colours and full signed response derivative.
Actual 12x4^3 periodic continuous SU2, s=beta=2.4, u=v=1,
b=2, seed 408, 200 burn and 300 retained sweeps, on the same
existing heatbath implementation. Raw fundamental D
-4.3019e-5 (descriptive block SE 4.1612e-5), conditioned
-1.0050e-5 (SE 2.6910e-5). Raw adjoint D -5.5514e-5
(SE 8.1965e-5), conditioned -2.6422e-6 (SE 4.4379e-5).
Fundamental E conditioned 2.7965e-5 (SE 1.0765e-4),
adjoint E 7.9926e-6 (SE 1.7456e-4). No denominator resolved;
no ratio or favourable sign reported. The derivative
estimates also remain noise-dominated. These observations
neither certify mixing nor support an asymptotic physical
rate. Preserve exact analytic evaluation and the failed
diagnostic. L5.b/c remain OPEN, both Clay flags false.
No added compulsory gate, CI, master mutation or kernel
acceptance.


## PM14. Weld the nonlinear Ward stress to the actual regularized crossing

15 December 2026. Continue PM10–13 at 970bf725. Reuse
[P.46](YMClayTerminalCenteredStapleWard20261207.md),
[TG127 SC1–9](YMClayP408ShiftedScore20261214.md),
[BA94](YMClayP408ContinuousBlockWeld20261211.md),
and [TG143](YMClayP408TerminalBandCut20261214.md).
Original Wilson/Haar Schwinger–Dyson, Casimir calculus and
elementary scalar integrating factors are prior mathematics;
retain JMD, donor and reviewer provenance. New deduction:
the exact compensated Ward response on the EXISTING
witness-scale regularized receiver, with its actual slow
grid and without dividing by D_s along the restoration.
This is not the missing dynamical sign.

Use the PM10 homogeneous mark guard: fixed-in-s real spatial
slice loop sums with a common representation Casimir C_R and
a common microscopic link length ell, no repeated links;
the reflected factors have disjoint time supports. Direct
sums or smearing coefficients are allowed only within the
same Laplacian eigenvalue. Do not assume this for arbitrary
time-extended, mixed-representation, growing-length or
noncontractible donor words. For the original fixed
finite period write D_s,E_s for the literal BC5 signed
products and M_s=D_s+E_s/4. All means use the same original
normalization. The positive transfer supplies D_s,E_s>=0.
Let W_D,W_E,W_M=W_D+W_E/4 be the raw product observables,
and put C(s)=2 C_R ell/(8s+4beta+3). By PM10d, for
P=D,E,M,

    P' = -Cov_s(W_P,K_1)/(4s) + h(s) P,
    h(s)=C(s)/(4s),   s>0.                         (PM14a)

All original nonlinear stress terms are in K_1. The contact
in PM11 cancels for the unregularized E/D, but does NOT
cancel for the SC1 regularizer with constant epsilon>0.
In fact with R=(E+epsilon)/(M+epsilon) and W=W_E-R W_M,

    (E+epsilon) (log R)' =
      -Cov(W,K_1)/(4s) + h(s) epsilon (R-1).        (PM14b)

The last term is negative for R<1, not a favorable error
that may be omitted. No intermediate uniform positive D
is available. Fix this by letting the scalar regularizer
satisfy epsilon'=h epsilon while keeping its endpoint
epsilon_beta=D_beta/16, where D_beta is fixed at the
endpoint of the same physical witness. This is an integrating
factor, not a change of the physical Wilson law, marks, or
clock. Set k=4beta+3. Explicitly

    epsilon_s = epsilon_beta
      [s(8beta+k)/(beta(8s+k))]^(C_R ell/(2k)).

Indeed h(s)=C_R ell/(2k)(1/s-8/(8s+k)).
The actual R_s now obeys the exact identity

    (log R_s)' =
      -Cov_s(W_E-R_s W_M,K_1)/(4s(E_s+epsilon_s)).
                                                               (PM14c)

The contact and scalar regularizer derivative cancel together:
E-R M=epsilon(R-1), not zero. Equivalently, multiply BOTH
physical moments by the same deterministic integrating
factor and use a constant regularizer in those variables.
R_s remains between 0 and 4; neither E_s nor D_s is ever
inverted. The endpoint R_beta is unchanged, hence the same
threshold R_beta>=1/4 implies E_beta>=13 D_beta/60.

## PM15. Original anchor, slow retained stress and exact remaining crossing

For fixed physical period and j, assume the BA91/94 calibrated
literal mark/blank admission and the positive inner-limit
endpoint D_beta of the hypothetical slow witness. Assume also
ell and C_R bounded in mesh, and beta comparable to log(1/a).
Choose s_min=a^k0 (units fixed by the mesh reference), with
fixed k0 sufficiently large to beat the polynomial raw product
and total score caps. The original raw differentiation bound
|P'|<=2||W_P||inf||A||inf and BA94 anchor imply D_smin,E_smin=o(1).
On [s_min,beta] the above explicit integrating factor has
a uniform positive lower bound relative to epsilon_beta:
its logarithmic loss is O(C_R ell log(1/a)/beta)=O(1).
Thus R_smin->1 at fixed physical period, and epsilon_s has
a polynomially bounded inverse there. No claim at s=0 with
the varying epsilon, and no assumption that a crossing lies
in the strong half of the path. For ell growing with mesh the
lower bound on epsilon can fail; keep PM14c exact but do not
claim this anchor/filter application without a separate
budget. The original fixed-epsilon SC1–9 or direct endpoint
remain available for other words.

In the literal SC1 three-cut allocation write W=F G_s, with
G_s=(1-R_s/4)(G_-+G_+-2G_0)-R_s G_0. Its mean is
epsilon_s(R_s-1), not zero. Split K_1 into K_I+K_J
by link-star stencil, with a sufficient enlarged common blank
in the two arcs as in SC2. Choose I,J so that each entire
stress stencil assigned to I avoids the partner G supports
by at least the SC2 distance, and vice versa for J and F.
Each star is finite range. Subtract the actual means separately:

    Cov_s(F G_s,K_1) =
       <F (K_I-E_s K_I),G_s>
      +<F,G_s (K_J-E_s K_J)>.

Apply the existing SC3–6 slow map B_s to the FOUR actual
slots after differentiation, not to individually smoothed
contact factors. Write Z_K(s) for the sum of the resulting
two inner products. The same SC5 polynomial error estimate
holds with K in place of A: PM10b gives |K_1|<=sum_e X_e
<=C beta times the number of links, and the same polynomial
cap holds for either subsum. The centering and stencil guards
are essential. On SC7's original log-scale grid, discarded
error is superpolynomial, including integration divided by
4s(E+epsilon_s), since 1/s<=a^(-k0), inverse epsilon_s is
polynomially bounded at fixed physical period, and the path
length is beta. No derivative of B_s or its spectral
projections is taken. No change to the SC8–9 invariance
budget for its output. Near-mark nonlinear stress remains
inside each complete product slot.

A sufficiently slow endpoint with E_beta/D_beta<13/60
forces a last passage R=1/2 to R=1/4 in [s_min,beta].
Equation PM14c implies on that passage

    integral Z_K(s) / [4s(E_s+epsilon_s)] ds
        = log 2 + o_mesh(1).                       (PM15)

The exact uncompressed integral is log 2. This is the
surviving signed stress budget on a hypothetical slow
endpoint, with the actual witness scale and no intermediate
D_s lower bound. A sufficient strict upper bound below
log 2 (uniform on these admitted slow endpoint passages)
would contradict it. One may alternatively use the existing
direct isotropic endpoint. Requiring absence of all interior
crossings on arbitrary paths is stronger than necessary;
retain the earlier P.408 recovery countercontrol. Neither
SC8–9 auxiliary near-invariance nor the per-star PM10b
energy inequality proves the needed bound on this combined
signed stress. Do not assert a positive margin from this
necessary identity or separately bound absolute values of
the two slots without paying the physical scale.

This pays the regularizer/contact/slow-map compatibility
for the guarded microscopic homogeneous SU2 class. It
does not prove the physical L5.b/c theorem, dense-word
admission, or group coverage. No additional compulsory
gate. Direct original P.408/TB3 remains the primary OR
target, both Clay flags false.

Verification: local single-thread Python/SymPy
[checker](../../scripts/check_ym_ward_regularized_crossing.py),
4683 exact symbolic/rational assertions PASS, executed
Git blob 3fb3baed71e6099b05892edaed93d09c8c96794f.
Checks cover the explicit integrating factor derivative,
both fixed and varying regularizer identities, exact split
score centering and endpoint threshold. Finite algebra
only, not continuous Wilson equilibrium, slow-grid numerical
sampling or a proof of the stress estimate. Extend the
existing scalar Lean owner without a kernel replay.
No CI, master mutation or independent acceptance.


## PM16. Full interacting weak-spatial interval: improved original column comparison

15 December 2026. Entry 2b7f181d. Reuse the 9 December
"full conditional spatial interaction: exact column comparison
and isotropic obstruction" in
[original P.408](YMClayTerminalFixedSmearUrsellCylinder20261208.md),
including its holonomy.1, column.full.1–4 and stationary
coupled-update proof. The previous one-step coefficient
tanh(beta) restricts the spatial coupling to O(exp(-2 beta)).
Here the exact defining SU2 character spectrum gives a
uniformly contracting block of O(beta) rows even in the
actual arbitrarily frozen spatial exterior. This is a
full interacting correlation estimate in a larger restricted
anisotropic interval, not an isotropic mass gap or a new
terminal. Prior mathematics: compact Peter–Weyl convolution,
Haar Ward identities, Bessel Turan inequalities (Baricz,
doi:10.1017/S000497271000002X; also classical integer-order
log concavity), Birkhoff cross-ratio and Dobrushin comparison.
Retain all original Wilson, Luscher, Balaban, JMD, donor
and reviewer attribution. Hao Shen arXiv:2611.39042
(28 November 2026), Thms 1.1–1.3, treats distinct semi-strong
orientation patterns in free boxes; do not assert a priority
claim for anisotropic mass-gap results or import his theorem
on our three large temporal orientations.

### A. Uniform bare temporal block

At beta>0 the normalized defining SU2 convolution k_beta
has Peter–Weyl eigenvalues lambda_n=I_(n+1)(beta)/I_1(beta),
n=0,1,..., with multiplicity (n+1)^2. This follows from
the character sin((n+1)theta)/sin(theta), Haar density
proportional to sin^2(theta), and the Bessel recurrence.
For x the real quaternion coordinate, the single-link
Ward identity beta E(1-x^2)=3 E x and 1-x^2<=2(1-x)
give lambda_1=E x<=2beta/(2beta+3). Strict positivity of
I_n and the integer-order Turan inequality imply
lambda_n <= lambda_1^n. For m=ceil(2beta+3), r=lambda_1^m
is at most exp(-3)<1/20. Absolute convergence of the
character expansion and |chi_n|<=n+1 give

    ||k_beta^{*m}-1||_inf
       <= sum_(n>=1) (n+1)^2 r^n
       = (1+r)/(1-r)^3-1 < 1/4.

The beta=0 kernel is already constant. All left/right
temporal transports in an open segment can be absorbed
into successive Haar coordinate changes; they remain
as endpoint transports. Thus the same [3/4,5/4] bound
holds for the m-step temporal kernel between ANY pair
of endpoint values and for all original frozen temporal
link fields. No assumption about periodic holonomy.

### B. Full conditional column with exterior spatial fields

Fix all original temporal links Q_T and all other spatial
columns. The conditional target spatial column is the
actual twisted nearest-neighbour temporal chain with
one-time spatial weights, each involving four original
spatial plaquettes. In the normalized trace convention
their weights lie between exp(-4s) and exp(4s). This
includes all exterior staples, not just a low-field chart.
For a length-m open segment the block kernel, excluding
endpoint weights, is therefore between
(3/4) exp(-4s(m-1)) and (5/4) exp(4s(m-1)).
Endpoint weights can be included in a positive right
message. The ratio of upper to lower block bounds is
at most (5/3) exp(8sm). When

    0 <= s <= s_* := 1/(256 m),

this is less than 3 (use exp(1/32)<=32/31).
Any two forward block-transition rows, after multiplication
by the SAME arbitrary positive future bridge message and
normalization, have crossed log-ratio oscillation at most
twice the logarithm of that ratio. The sharp exponential
tilt bound of column.full.1 gives total variation at most
1/2. The reverse transition has the identical bound.
No restriction on the future message or on pinned endpoints.

For a changed left endpoint of a bridge with right endpoint
fixed, sequentially couple the skeleton at spacings m by
maximal block-transition couplings, and then conditionally
sample the original intermediate segment in both copies.
At distance d>=1 from the changed endpoint the mismatch
probability is at most (1/2)^floor(d/m): when the preceding
skeleton endpoint agrees, the next one can be coupled
identically and the entire interior law is the same.
The last shorter segment requires no contraction; its
preceding endpoint bound suffices because the right endpoint
is fixed. This also covers bridges of length <m. Reverse the
construction for the changed right endpoint, then glue the
two couplings through the intermediate bridge law. Cutting
an unpinned cycle at a prescribed time yields the two changed
endpoints of the same open chain, with the actual twist.
The resulting single coupling simultaneously gives the
two directed arc bounds; it is not just a collection of
one-site total variation estimates.

Changing one spatial link in another column at time r
modifies one site weight of the target column. The marginal
at r has total variation at most tanh(s) per common spatial
plaquette, by the original log-weight oscillation <=4s.
Condition on the coupled values at r, and use the above
bridge coupling when they differ. With cyclic distance in
the two directed arcs d and N-d the mismatch kernel is

    K_m(t,r)=1 for t=r;
    K_m(t,r)=2^(-floor(d/m))+2^(-floor((N-d)/m)) otherwise.

Pins cut the free segments and only reduce the same bound.
For a changed pinned endpoint of the target column use
the corresponding directed bound directly. For several
changes telescope and glue the actual conditional couplings.
No assumption of independence of the differing sites.

### C. Strict weighted comparison on the literal periodic law

Reuse the original column update and pin-forcing argument.
Choose gamma=log(4/3)/m. Each directed sum with weight
exp(gamma d) is at most

    sum_(k>=0) m (4/3)^(k+1) (1/2)^k = 4m.

There are 12 spatial co-plaquette incidences per spatial
link, counting multiplicities. Thus the original complete
weighted influence matrix C has row budget

    q_gamma <=12 tanh(s)(1+8m)
            <=108/256 < 1/2.

This includes every other spatial column and every time,
with no volume or period factor. For the exponential
weight w_i=exp(-gamma dist_cyclic(t_i,time(S_G))) on free
sites, Cw<=q_gamma w. Each changed same-column pinned
endpoint costs <=(4/3) w_i, hence their two directed costs
are <=4w_i. Other-column pinned forcing costs at most
q_gamma w_i (use w=1 on pins). The exact random-column
coupled-update comparison from column.full.2 applies:
both marginals remain their own actual pinned Wilson laws,
and the weighted mismatch transient contracts by
1-(1-q_gamma)/B per update for B free columns.
This yields mismatch <=(4+q_gamma)/(1-q_gamma) w_i <=9w_i.
No assertion about the actual sampler mixing time as B
grows is needed.

For separated bounded real marks F,G with deterministic
spatial link supports S_F,S_G, caps B_F,B_G and shortest
cyclic temporal separation d, the full conditional
comparison therefore gives

    |Cov(F,G | Q_T)| <=18 B_F B_G |S_F| exp(-gamma d).

Complex marks can split real/imaginary parts or use the
same absolute oscillation bound. Restore the ORIGINAL
marginal of Q_T. For the literal gauge-invariant translated
marks in P.408/BC5, conditional mean terms from Q_T
cancel under the zero-sum placement filter by holonomy.1:
time-translated frozen temporal configurations are related
by a periodic site gauge change, with their holonomies
conjugate, and no change of normalized conditional means.
This statement is only for the admitted translated
gauge-invariant marks, not arbitrary functions of Q_T.
The complete signed BC5 moments D_s,E_s thus obey the
sum of the above bounds over all actual placements. Both
blanks remain present. This is a bound on the full
interacting signed moments, not just their private part.

### D. BIDI payment on the existing PM14–15 crossing

On the fixed-physical-period mesh-first calendar,
beta comparable to log(1/a), and positive physical
separations of all placements, gamma d is bounded below
by a constant times 1/(a(1+beta)). It beats every
polynomial mark cap and support cardinality. Uniformly
for 0<=s<=s_*, both complete D_s,E_s are O(a^K) for
every fixed K (constants depend on fixed period/marks).
This strengthens the PM15 polynomially small anchor to
a complete interacting interval of inverse-logarithmic
width. For its guarded homogeneous fixed microscopic
length class, use the SAME epsilon_beta=D_beta/16 and
epsilon_s from PM14, on [s_min,s_*]. Its lower bound
relative to epsilon_beta was proved in PM15. Therefore
R_s=1+O(a^K) for every fixed K on the admitted positive
endpoint witness calendar. In particular no last passage
from 1/2 to 1/4 can start there for sufficiently small a.
The exact signed Ward integral over [s_min,s_*] is
log(R_smin/R_s*)=o_mesh(1); do not infer an absolute
integral bound or pointwise stress sign. The existing
SC5–6 compression can also be used on this interval at
its original guards. A hypothetical slow endpoint now
requires the same log 2+o_mesh(1) signed crossing
entirely in (s_*,beta], where the above strict comparison
is not available. The isotropic endpoint and common
physical constant remain unproved.

No new regularizer, no new mandatory criterion, no
change to BA94/TG143 or the original dense-word and
all-group admissions. This is scoped to the defining
SU2 temporal character kernel and the admitted translated
gauge-invariant mark geometry. In particular do not
multiply the weak-spatial estimate by an extrapolation
factor and claim strong-path attenuation. Strong
collective stress L5.b/c remains OPEN.

Verification: local single-thread Python/SymPy
[checker](../../scripts/check_ym_block_column_wedge.py),
49,926 exact rational/symbolic assertions PASS, executed
Git blob bccad372b1cf3059ff1a97b4fdbdab1e83c8ea66.
Checks cover the character-tail majorant, block ratio
constant, cyclic weighted row budgets, finite positive
kernels with arbitrary future weights, and pin forcing.
The finite checks are NOT continuous Wilson equilibrium,
an empirical sign test, or verification of the analytical
coupling theorem. Scalar Lean receiver source written,
kernel unchecked. No CI or master mutation; no independent
acceptance. Both Clay flags remain false.


## PM17–18. All-representation compensated stress and reverse contact transport

15 December 2026. Entry 2ac05635. Extend P.46 A.1, PM10–16 and
the original P.408/TG143 receiver. Prior compact Haar Ward identities,
Peter–Weyl, Casimir calculus and Wilson/Balaban mathematics retain
their provenance. New source-specific synthesis: weighted normal and
Casimir correction with nonnegative local budget, plus exact terminal
mark transport on the original coupled path. No mass-gap claim.

**PM17.** Use the actual faithful unitary representation rho, normalized
real Frobenius inner product and its induced Lie metric. The full original
weighted star r=sum c_p v_p, B=sum c_p, z=<rho(U),r>, X=B-z has tangent
projection T and residual normal N=r-z rho(U)-T. The based plaquette
orientation is chosen so that <rho(U),v_p>=Re tr_rho P_p.
Put P=sum_(p<q)c_p c_q(1-<v_p,v_q>). Then exactly

    ||grad_e S||^2=||T||^2,
    Q0=X^2+2P+||N||^2=2 B X-||grad_e S||^2.

The matrix Casimir C=-sum v_a^2 in an induced orthonormal Lie basis
is positive semidefinite, commutes with rho and has normalized trace
d=dim G. No irreducibility assumption. Put Lambda=||C||op and
Z_e=sum c_p Re tr_rho[C(I-P_p)]. The Hermitian part of I-P_p is
positive semidefinite, so 0<=Z_e<=Lambda X. The literal link Laplacian
is Delta_e S=d B-Z_e. Thus with h_e=||grad_e S||^2-Delta_e S,

    Q_e=Q0+Lambda X-Z_e,
    0<=Q_e<=(2 B+Lambda)X,
    Q_e+h_e+d B=(2 B+Lambda)X.                   (PM17)

For irreducible rho, C=d I and the correction Lambda X-Z_e vanishes.
For defining SU2, the residual normal also vanishes, recovering PM10.
All six actual weighted staples and their noncommuting products remain.

For the PM10 direction a_e (spatial u(t), temporal
-(u(t)+u(t+1))/2) put w_e=a_e/(2 B_e+Lambda),
K_u=sum w_e Q_e, L_u=sum w_e Delta_e. The complete plaquette incidence
is 4u(t) on spatial and zero on temporal plaquettes. Haar Ward gives

    4s Cov_s(W,A_u)=-Cov_s(W,K_u)-E_s[L_u W].     (PM17a)

The last term is exact for a smooth original W; no sign assumed for
the signed stress K_u or its covariance. No independent star law.

**PM18.** Take u=1 and transport the literal endpoint mark H_beta
backwards in s on the finite Peter–Weyl span of its original raw
link support, not on an independently normalized model. Let

    dH_s/ds = L_1(s) H_s/(4s),  H_s|_(s=beta)=H_beta.

The link Laplacians commute, the coefficients are deterministic,
and translation, reflection and gauge action commute with this
transport. It is exact on finite character/spin-network spans,
including repeated-link words and mixed Casimirs. Time-extended
marks require the original BC5 disjoint-support and reflected
transfer admission. This signed heat equation is NOT a bounded
backwards evolution on arbitrary L2; never assume that.

For two disjoint reflected placements of H_s, the link product
rule has no mixed derivative since their link supports are
disjoint. Each original signed product W_s (D,E,M) obeys
W'_s=L_1 W_s/(4s). Therefore its full derivative on the original
law cancels the Ward contact identically:

    d_s E_s W_s = -Cov_s(W_s,K_1)/(4s).           (PM18a)

The terminal mark is unchanged; the constant epsilon=D_beta/16
now works for R=(E+epsilon)/(M+epsilon), M=D+E/4:

    (log R)'=-Cov_s(W_E-R W_M,K_1)/(4s(E+epsilon)).

No varying scalar regularizer or common Casimir/length restriction
is needed on this moving finite-span mark route. All reflected
positivity assumptions and original signed placements remain.

For s_min=a^k0 and beta comparable to log(1/a), the integrated
absolute coefficient of each spatial Laplacian is at most
log(beta/s_min)/(16 beta), and that of a temporal Laplacian at most
log(beta/s_min)/(48 beta). Thus if the sum of absolute individual
link Casimir eigenvalues on each component is uniformly bounded,
and the sum of component sup norms has the original polynomial
cap, the transported mark has the same polynomial cap (constant
may depend on k0). The original BA94/AS anchor applies when its
actual separated support, calibration and uniform cap admissions
hold; the raw small-s differentiation comparison at s_min uses
the mark frozen at H_smin. Growing Casimir/support complexity
requires its own cap: no extension to arbitrary dense calibrated
words or a global backwards heat equation is implied. PM16's
stronger weak-spatial interval remains at its stated SU2 scope.

If a positive endpoint witness and those original anchor and
positivity guards hold, the last passage from 1/2 to 1/4 again has
the exact signed stress integral log 2. Existing slow-slot
compression may be used only with its original support/cap
guards, including these transported marks. The surviving
collective integral still needs strict exclusion on the physical
calendar, or the direct isotropic P.408 alternative. Neither
normal positivity nor contact cancellation establishes its sign.

Evidence: local Python/SymPy checker
[check_ym_general_compensated_stress.py](../../scripts/check_ym_general_compensated_stress.py),
915 exact assertions PASS, executed Git blob
df41fbc7cb7e01b714997b6b4642e91d91702fab. Four actual compact-matrix
representation fixtures (defining SU2/SU3 and each plus a trivial
summand), rational weighted six-staple projections, exact Casimir
and incidence checks on side-three periodic 4D graph, symbolic
mixed-contact cancellation. These are not full continuous Wilson
equilibrium, an isotropic bound, or a kernel proof. Scalar Lean
identities source-written, kernel unchecked. Both Clay flags false.


## PM19–21. All-group column anchor, later backward transport, and a strong-path obstruction

15 December 2026, entry 02b3a862. Extend PM16–18 on the original
Wilson/BA91/94 and P.408/TG143 calendar. Classical compact heat
kernel Gaussian bounds and long-time convergence (e.g. Choulli,
Kayser, Ouhabaz, doi:10.1017/S0004972715000611), binomial
convolution, conditional bridge coupling and Haar invariance are
prior mathematics. Preserve Wilson/Balaban, JMD and donor/reviewer
provenance. The new source-specific applications are the general
group block anchor, reverse transport initiated at that anchor,
and an actual frozen-exterior obstruction to worst-case comparison.
No additional mandatory theorem or physical gap is claimed.

### PM19. All-group original interacting weak interval

Fix a compact connected G with a faithful finite-dimensional
unitary representation, its normalized trace deficit d_rho and
an invariant Riemannian metric. Faithfulness and the injective
differential give a unique zero of d_rho at identity and quadratic
comparison with squared geodesic distance (local Taylor and
compactness away from identity). Thus Z_beta is comparable to
beta^(-dim G/2) for beta>=1. The normalized central Wilson density
k_beta has sup <=C_G beta^(dim G/2). The standard compact Gaussian
heat upper bound p_t(g)<=C t^(-dim G/2) exp(-dist(1,g)^2/(C't))
for 0<t<=1 (Haar probability convention) yields, by choosing
tau>0 sufficiently small, k_beta>=theta p_(tau/beta) pointwise
for fixed 0<theta<1. Define q=(k_beta-theta p)/(1-theta).
It is a nonnegative central probability density with sup
<=C_G beta^(dim G/2). The heat kernel is used only for this
comparison, not as the physical transfer.

Central convolution commutes, so k_beta^(*m) is the exact
binomial mixture of p_(j tau/beta)*q^(*(m-j)), with the zero
powers interpreted as delta identity. Choose T so ||p_t-1||inf
<=1/8 for t>=T, using compact connected heat convergence.
For j>=theta m/2 and m>=2T beta/(theta tau), the mixture term
has sup deviation <=1/8 by convolution contraction. Each
remaining term has sup deviation <=C_G beta^(dim G/2)+1,
since at least one factor is p or q, both with this sup cap.
Its binomial probability is <=exp(-theta m/8) by the usual
Chernoff lower tail. Choosing m=ceil(C_G beta) sufficiently
large makes the total bad contribution <=1/8 uniformly beta>=1.
Therefore 3/4<=k_beta^(*m)<=5/4.

Open temporal transports at fixed actual temporal links are
absorbed by Haar coordinate changes, with closing twists
retained as in PM16. The four spatial trace weights per
column site still lie in [exp(-4s),exp(4s)] for the normalized
faithful trace. Thus PM16 B–C, including the two-directed
bridge coupling, the arbitrary future message bound and
the literal column-update proof, apply with this m.
For s_* =1/(256m), gamma=log(4/3)/m, the same full row budget
12 tanh(s)(1+8m)<=108/256<1/2 holds. Conditional covariance
bound 18 B_F B_G |S_F| exp(-gamma d) follows on the original
frozen temporal law and original periodic graph. Restore
the actual temporal marginal using the existing holonomy.1
translation identity for the admitted gauge-invariant
translated marks, not for arbitrary time-dependent functions
of the temporal links. With polynomial mark and support caps,
beta comparable to log(1/a), and positive physical blanks,
the complete signed D_s,E_s are superpolynomially small
throughout 0<=s<=s_* in the mesh-first order. This is an
all-group extension of the interacting anchor only.

### PM20. Reverse transport from the last proved anchor

Use PM18 with u=1 but only on [s_*,beta], as required by
the actual backward crossing. On a simultaneous link
Laplacian eigencomponent with nonnegative summed spatial
and temporal Casimir values C_sp,C_t, the backward multiplier is

 exp(C_sp I_sp(s) - C_t I_t(s)),
 I_sp(s)=int_s^beta dr/[4r(8r+4beta+Lambda)],
 I_t(s)=log(beta/s)/[4(12beta+Lambda)].

The temporal contribution is damping, not an additional
amplification. I_sp(s)<=log(beta/s_*)/(16beta)
=O_G(log(2+beta)/beta) on this interval. In particular
C_sp<=C beta^2/log(2+beta) costs at most exp(O_G(beta)),
hence a polynomial in 1/a on the admitted logarithmic
calendar. If the sum of endpoint eigencomponent sup caps
and the support cardinality are polynomial, the transported
mark has the same type of cap uniformly on this interval.
The exact primitive for I_sp is
log(r/(8r+4beta+Lambda))/(4(4beta+Lambda)).
Components with temporal damping may satisfy the exact
exponent budget even without this sufficient spatial cap.
No bound on arbitrary infinite expansions or macroscopic
growing Casimir words follows.

Apply PM19 at s_* with H_s* frozen at its actual transported
value, with original translated support/positivity guards.
For an admitted positive mesh-first endpoint D_beta,
epsilon=D_beta/16, this yields R_s*=1+o(1).
No tiny polynomial s_min, no backwards transport to zero,
and no common microscopic Casimir are required.
The exact PM18 covariance identity therefore forces the
same last passage from 1/2 to 1/4 wholly in (s_*,beta]
on a sufficiently soft endpoint. Its integral is log 2.
This broadens the admitted mark class on this route;
it does not exclude the crossing.

### PM21. Reverse-solve against the actual worst-case column obstruction

Defining SU2, nonaliased original periodic 3+1 lattice
(side >=3), fix all temporal links to identity and freeze
all other spatial columns. The selected column's original
temporal factor is the nearest-neighbour central convolution
on its actual cyclic history. Each time has four spatial
staples. The four opposite parallel links are distinct,
and can realize arbitrary four unit quaternions as staples
by setting the connecting transverse links to identity.
Choose the exterior at every time other than r to give
staples 1,-1,i,-i, so their total field is zero. At r,
three fixed unit quaternions are
1, -1/2+(sqrt(3)/2)i, -1/2-(sqrt(3)/2)i;
they sum to zero. The remaining staple can be changed
from +1 to -1 by changing ONE opposite parallel link.
The other selected-column fields do not change. This
uses only legitimate frozen raw links of the original
Wilson action, not independent plaquette variables.
The conditional column has spatial weight exp(+-s Re q_r).

Without this single site field the exact periodic column
law has Haar marginal at r: simultaneous left translation
of all entries preserves all nearest-neighbour factors.
Therefore in the two exteriors the actual conditional
marginal at r is exactly proportional to exp(+-s Re q)
against Haar. Its TV distance tends to one as s->infty.
For example under the positive law the mass of Re q<=0
is <= C s^(3/2) exp(-s) for s>=1, by the compact SU2
Laplace lower bound on the normalizer; reflection gives
the negative law. TV >=1-2 C s^(3/2) exp(-s).
The full-column TV is at least the one-site TV.
Every one of the four distinct opposite-link neighbours
admits this construction separately. All conditional
densities and these TV values are continuous at finite
s,beta; the full-support original exterior law gives
the same essential-supremum obstruction by approximation.
Consequently a worst-case site-influence row sum with
these four entries cannot be <1 at isotropy beta->infty,
even using the full temporal column. This is not a
counterexample to actual Wilson clustering or the gap.

The obstructing exteriors themselves are energetically
unusual: if the spatial staple resultant has norm <=1,
then the four original spatial deficits sum to at least 3
for every target link. Under the inherited strong-path
all-set exponential moment the corresponding original-law
event costs <=C exp(-c s). This is not a bound on its
normalized marked tilt or on the collective response of
the good complement. In particular the backward endpoint
demands exclusion only on the actual visible slow
witness, not contraction for these arbitrary frozen
exteriors. Do not impose a worst-boundary comparison at
strong coupling as an independent requirement. The
source-specific missing estimate is still the complete
annealed signed interaction at physical scale, including
the coherent good exterior and the mark-relative rare
payment (if using an exterior split). No sign or
uniform L5 margin follows from PM19–21.

Testing: local single-thread Python/SymPy checker
[check_ym_collective_column_bidi.py](../../scripts/check_ym_collective_column_bidi.py),
1624 exact assertions PASS, Git blob
71cc14c1651241b0a77827a379045b209036dc82. Finite cyclic
convolution controls, periodic column marginal and tilt,
literal opposite-link incidence on a nonaliased 4D torus,
exact SU2 quaternion fields, primitive and row constants.
The heat-kernel comparison and continuous strong-path
obstruction are analytical, not numerical equilibrium
verification. Lean scalar source only (kernel unavailable
locally). No CI, master mutation or independent acceptance.
B2/L5.b/c OPEN, both Clay flags false.


## PM22–24. Exact regular angular column response and coherent nonlinear fixed directions

15 December 2026. Entry 8eee03b0, mergeable on inspection.
Continue PM19–21, TG112–113, TG160, STS1–4, TG177, P.46,
and original TG143/P.408. Classical compact rotation Ward identity,
ferromagnetic Ising sign expansion, covariance differentiation and
reversible Dirichlet forms are prior mathematics. Wilson/Luscher,
Balaban, JMD, donor, reviewer and hyperfabric source attributions
remain unchanged. New application: exact normalized angular
susceptibility on the literal frozen Wilson column with aligned
fields, and a nonflat helical fixed direction of the nonlinear
conditional mean map on a regular original exterior. No new gap
criterion or physical attenuation claim.

### PM22. Exact collective angular response including all temporal rows

Defining SU2 in unit quaternion coordinates. Fix the actual
temporal links to identity and all other spatial columns. On a
cyclic nonaliased column of length N, suppose the resultant of
the four spatial staples times s is B_t n, B_t>0, with one common
unit quaternion n. No restriction on beta>=0 or variation of B_t.
The actual conditional density is proportional to

 exp(beta sum_t q_t dot q_(t+1) + sum_t B_t n dot q_t)

against product S3 Haar. This is the complete column conditional
of the original Wilson law, not a product or Gaussian chain.
Choose n as coordinate 0 and transverse coordinate a=1,2,3.
Write m_t=E q_t^0 and C_tu=E[q_t^a q_u^a]. Transverse means vanish
by residual O(3) invariance; C is the same for each transverse
direction and cross-directions vanish. A simultaneous rotation
of every quaternion in the (0,a) plane preserves the entire
temporal action and Haar. Its generator has X q^a=q^0,
X q^0=-q^a. Integrate X of q_t^a times the unnormalized density:

 m_t = sum_u B_u C_tu.                              (PM22a)

All C_tu>=0: fix the other three components at every time and
the absolute values of the a components. The remaining signs
have the exact zero-field ferromagnetic Ising cyclic weight
exp(sum beta |q_t^a q_(t+1)^a| sigma_t sigma_(t+1)).
The elementary tanh bond expansion makes every two-sign
correlation nonnegative. Average over the literal original
conditional magnitudes. Also C_tt>0 by full support. Hence
m_t>0. C is symmetric PSD by the covariance identity.

Perturb each field direction by an infinitesimal transverse
vector h_u at fixed B_u. The derivative of the conditional
MEAN DIRECTION at t is exactly sum_u P_tu h_u, where

 P_tu = B_u C_tu / m_t.

PM22a gives P 1=1, P>=0 and detailed balance with unnormalized
positive weight pi_t=B_t m_t: pi_t P_tu=B_t B_u C_tu.
The symmetric conjugate of P is diag(sqrt(B_t/m_t)) C
diag(sqrt(B_t/m_t)), hence PSD. The exact response form is

 <h,(I-P)h>_pi
   = (1/2) sum_tu B_t B_u C_tu |h_t-h_u|^2.          (PM22b)

This gives a nonnegative, fully coupled angular difference
budget without bounding separate covariance entries. It removes
only a common angular direction and does not remove the
full conditional magnitude or generated exterior interaction.
It is an auxiliary angular susceptibility, NOT the physical
transfer or its slow relative-energy spectral projection.
The aligned-field restriction is exact; no claim that arbitrary
regular original exteriors satisfy it or that their marked
probability concentrates here.

### PM23. Exact nonlinear fixed directions on the regular exterior

At time-independent fields the mean vector is m(B)n,
where B is the norm of the spatial resultant times s, and m(B)>0
for B>0 by PM22. Thus the conditional mean DIRECTION map for
a spatial link in direction i, with transverse links and
temporal links fixed to identity, is exactly

 Phi_x = (sum_(j!=i) (q_(x+ej)+q_(x-ej))) /
                 |sum_(j!=i) (q_(x+ej)+q_(x-ej))|.

The spatial sum has four distinct opposite parallel links.
All temporal couplings and the cyclic closing term remain in
the conditional integral. No assumption of independent columns.
This formula concerns a conditional mean evaluated at a frozen
exterior, not a simultaneous update of the full interacting law.

For a static helical field on the spatial torus of side L>=3
take q_x=exp(i k x_j), j!=i, k=2 pi/L, where i in the exponent
is the quaternion imaginary unit (not the spatial index).
The other transverse coordinate does not vary. The four
opposite links sum to 2(1+cos k) q_x, with positive coefficient.
Consequently Phi_x=q_x exactly at every x, for every s>0 and
beta>=0. The i,j plaquette trace is cos k, so the field is
not flat for k nonzero. All temporal plaquettes and other
spatial plaquettes have zero deficit. For L comparable to
1/a at fixed physical spatial width the nonzero normalized
deficit is 1-cos k=O(a^2), weighted beta deficit O(beta a^2).
This is a regular original exterior by the local deficit
criterion; it is not an equilibrium configuration distribution,
and its existence does not prove a slow physical witness.

Linearization at the aligned identity array for static
transverse angular perturbations is exactly the four-neighbour
average, with Fourier multiplier (cos k1+cos k2)/2.
The first nonconstant spatial mode therefore has loss
(1-cos(2 pi/L))/2=O(a^2). This is a different obstruction
from PM21's rare cancelling staples: even on regular frozen
exteriors the normalized mean-direction map need not contract
all nonconstant curvature directions. In particular rare-event
removal cannot by itself turn this map into a strict
macroscopic contraction. The helical direction is not
identified with an actual slow spectral vector; no inference
from this auxiliary iteration to physical time.

### PM24. BIDI disposition: retain the actual coherent reaction

Backward: TG143/P.408 needs a strict common physical margin
on the original late marked witness, not a worst-case or
mean-direction contraction on frozen exteriors.
Forward: PM22 supplies the exact conserved common angular
direction, reversible nonnegative difference form and PM23
the exact nonflat regular mean-direction fixed points.
Therefore any attempt to use this angular consumer alone
to exclude a slowly varying mode must retain the complement
of that consumer: actual magnitude, mixed noncommuting
orientations, exterior likelihood and the complete signed
moving marked covariance. These are not new independent
max-cut rows. They already belong to the single L5.b/c
physical response. No identification of this P with GB1's
observation, L-R or the original transfer K. In particular
a positive auxiliary Dirichlet form is not the missing sign.
The original PM18 signed stress integral is not bounded
by PM22b without an additional source-specific connection.
Neither the helical control nor the ferromagnetic conditional
sign law provides that connection. Both Clay flags false.

Local exact testing: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
timeout 90s python scripts/check_ym_aligned_column_angular.py,
2175 assertions PASS, executed Git blob
5fc12e6a778c238df5bffd87193a54f592a4f119.
Actual continuous S3 Haar polynomial Ward coefficients through
degree four on two and three cyclic sites, positive finite
conditional Ising sign controls, rational reversible
covariance controls, exact algebraic helical fields at five
periodic sizes. Not a continuous equilibrium or continuum
gap test. Scalar Lean source added, no local Lean/Agda
executable found. No CI, master mutation or independent
acceptance. No additional compulsory theorem.


## PM25–27. Original coherent angular escape: a paid sector of the signed physical integral

15 December 2026, entry c0e7cc27, mergeable on inspection.
Continue PM19–24, TG102 HR1, TG149–151, TG177 OS1–5, TG184–186,
P.98 RB1–4 and the actual PM18/P.408 crossing. Classical
quaternion rotation, maximal-tree gauge choice, Haar change
of variables, exponential Markov inequality and finite
covering arguments are prior mathematics. Wilson DOI
10.1103/PhysRevD.10.2445; Luescher DOI 10.1007/BF01614090.
Preserve original Balaban/JMD/donor/reviewer provenance.
New DASHI application: an exterior-uniform, gauge-invariant
screen for large coherent action-improving angular orbits
on literal parallel-link hyperplanes, with a direct
mesh-first relative payment of their ORIGINAL signed
moving-mark stress integral. No physical gap claim.

### PM25. Complete coupled forward geometry on one parallel-link layer

Defining SU2, nonaliased periodic lattice; fix spatial
direction i and a starting coordinate x_i=l. Freeze the
complete original complement of the parallel i-links in
this layer, including all temporal links. Write their
unit quaternions q_x. Each incident plaquette contains
two such links, both starting in the SAME layer. For an
orthogonal direction j (including time), if a=U_j(x),
b=U_j(x+ei), its real trace is exactly

 Re(q_x b q_(x+ej)^* a^*) = q_x dot O_xy q_y,
 O_xy q = a q b^*, y=x+ej.

Thus O_xy is a real orientation-preserving orthogonal
connection. The entire nonconstant conditional log
weight is A(q)=sum_(xy) c_xy q_x dot O_xy q_y, with
c_xy=s for spatial j and beta for temporal j.
All incident faces and closing seams are included.
There is no independent-link, aligned exterior or
Gaussian assumption. Distinct i layers are conditionally
independent given the non-i links, though that fact is
not needed for the following probability bound.

In each hyperplane perpendicular to i choose the same
deterministic transverse-coordinate spanning tree,
built only from non-i links. Use its rooted frame to
express the two ends of each q_x. Conditional product
Haar is unchanged by these fixed left/right translations.
Under arbitrary gauge transformation the framed q_x in
one layer are transformed by one common SO(4) matrix
(the two residual root SU2 transformations); framed
O_xy transform by conjugation with that matrix. No
tree links or non-tree closure holonomies are deleted
from the original law.

For an actual transverse spatial axis j, side L_j and
integer m=1,...,L_j-1 define in the framed coordinates

 h_x = cos(2 pi m x_j/L_j) e0 + sin(2 pi m x_j/L_j) e1,
 v=e2.

For any common O in SO(4) and theta in the circle,
let T_(O,theta) rotate q_x through theta in the oriented
plane (O h_x,O v), acting identically on its orthogonal
complement. This is a simultaneous one-parameter
orthogonal rotation on the whole layer, with the
exterior fixed. Every fixed T is a product-Haar
preserving bijection. The rotation family is invariant
under the actual root-gauge conjugations because O
ranges over SO(4). Hence the gain supremum

 G_(i,l,j,m)(q)=max_(O,theta) [A(T_(O,theta)q)-A(q)]

is a nonnegative gauge-invariant function of the
original raw configuration. Maxima exist by compactness.
The original conditional law is not replaced by an
orbit-normalized law.

For O fixed decompose q_x=r_x+p_x into its residual
and plane components, and let J_x be the positive
quarter-turn of p_x in the plane. Keep every actual
connection. Define B,C,D,L,M by summing c_xy times,
respectively,

 p_x dot O_xy p_y;
 J_x p_x dot O_xy J_y p_y;
 p_x dot O_xy J_y p_y + J_x p_x dot O_xy p_y;
 p_x dot O_xy r_y + r_x dot O_xy p_y;
 J_x p_x dot O_xy r_y + r_x dot O_xy J_y p_y.

Then EXACTLY

 A(T_(O,theta)q)-A(q)
   = (cos theta-1)L + sin theta M
       + sin^2(theta)(C-B) + sin(theta)cos(theta)D.       (PM25a)

This is a complete coherent nonlinear orbit difference,
not an expansion in small plaquette deficits. In
particular the two quarter-turns give

 G >= C-B-L+|M|,       G >= -2L                          (PM25b)

(the second uses theta=pi). No sign of C-B, L or M
separately is assumed; the actual noncommuting exterior
is retained in every coefficient.

### PM26. Uniform original-law angular escape screening

For any fixed candidate T and literal normalized
conditional law mu(dq)=exp(A(q))dq/Z_ext, Haar
change of variables gives EXACTLY

 E_mu exp(A(Tq)-A(q)) = 1.

Consequently mu(A(Tq)-A(q)>=t)<=exp(-t) for
t>=0. No independence or weak-spatial comparison is
needed and the exterior can be arbitrary.

To take the supremum, use a deterministic delta-net
on SO(4) in Frobenius norm and on the angle circle
in circular distance. SO(4) lies in the 16-dimensional
matrix cube, so representatives of occupied grid cells
give at most (C/delta)^16 net points; the circle adds
one power. For two candidates within delta, each
rotated quaternion differs by at most 3 delta:
conjugation by O costs at most 2||O-O'||op,
and the angle change at most its circular distance.
Hence each complete bond difference changes by <=6
delta and the summed gain by <=6 beta M_l delta
when 0<=s<=beta, where M_l counts the incident faces
on this layer. Take delta=1/[1+6 beta M_l].
The same deterministic net works for every exterior
in its actual rooted frame. Conditional union bound:

 Pr(G_(i,l,j,m)>=t | exterior)
   <= min(1, e [C(1+beta M_l)]^17 exp(-t)).              (PM26)

Integrate against the actual exterior marginal.
Union over all spatial i, layers l, transverse
spatial j and m as above. On the fixed physical
box/period mesh-first calendar the number of candidates
outside SO(4)/theta and each M_l grow polynomially
in 1/a, beta comparable to log(1/a). Put T_a=a^(-1/2)
in dimensionless reference units. For the event
Bad_a(s) that ANY of these gains exceeds T_a,

 sup_(0<=s<=beta) Pr_s(Bad_a(s))
   <= poly(1/a,beta) exp(-a^(-1/2)) = O(a^K)

for every fixed K. This is an actual original
normalized Wilson probability estimate, uniformly
throughout the restoration, even at isotropy. On
the complement PM25b and the full +/- theta
inequality from PM25a hold with G<=T_a, for EVERY
admitted orbit. The construction does not assert
smallness of all action fluctuations or all
collective angular changes.

The PM23 static helix is now genuinely addressed
on the original measure: for transverse links
identity and q_x=h_x (m=1) on a full i-layer,
theta=pi/2 sends every q_x to v, keeps the temporal
and other transverse terms fixed and improves the
actual j-face log weight by

 gain = s N_l [1-cos(2 pi/L_j)],

where N_l is the number of vertices in the layer
(one forward j-face each). On the fixed positive
physical widths and period N_l is comparable to
a^(-3), L_j to a^(-1). Thus for the full PM19
restoration s>=s_* comparable to 1/beta this gain
is at least c/(a beta), eventually >T_a.
The helix and all gauge-equivalent configurations
with this gain are in Bad_a. More generally the
screen includes any configuration with a sufficiently
large gain, regardless of whether it is close to a
helix in raw link coordinates; no assertion about
the size of a neighborhood in the marked law is
required. This does not exclude every smooth curved
configuration or identify the probability of the
physical soft spectral packet with that of a helix.

### PM27. Direct physical backward consumption, not auxiliary contraction

Use the actual PM18/20 regularized ratio on its
admitted positive endpoint, both reflected arcs,
original finite-span transported mark and support
guards. Fix the late index and physical period
first, so D_beta has positive inner-limit lower
bound, epsilon=D_beta/16, and E_s,D_s>=0 on the
admitted reflected source. Write

 R_s=(E_s+epsilon)/(D_s+E_s/4+epsilon),
 W_s=W_E-R_s W_M,
 K_s=PM17 compensated signed stress.

Here R_s<=4, and E_s+epsilon>=epsilon. All raw
marked products have polynomial sup caps by PM20
where its component-cap and Casimir guards hold.
PM17 gives the elementary full stress cap
|K_s|<=sum_e |a_e| X_e<=C beta (#links)
for u=1, since X_e<=2B_e. Thus the exact centered
integrand admits the relative estimate

 | E_s[1_Bad W_s (K_s-E_s[K_s])] |
     <= 2 ||W_s||inf ||K_s||inf Pr_s(Bad_a(s)).

At fixed positive endpoint lower bound the integral
of this error divided by 4s(E_s+epsilon), over ANY
subinterval of [s_*,beta], is O(a^K) for every fixed K:
the prefactor is polynomial, and log(beta/s_*) is
O(log(2+beta)). This is a signed physical-denominator
payment before the late-period limit, not a raw
unweighted probability substituted for a marked norm.
If a different admissible calendar has only a
polynomial inverse denominator, the same argument
works; no arbitrary exponentially small mesh-first
denominator or diagonal limit exchange is assumed.

In particular on the literal last passage [s1,s2]
from 1/2 to 1/4 the complete PM18 integral equals log2.
It now equals, up to o_mesh(1),

 integral_(s1,s2)
 E_s[1_(Bad^c) W_s (K_s-E_s[K_s])] /
                      [4s(E_s+epsilon)] ds = log2+o_mesh(1).

Do not condition and renormalize the good law;
the original mean stress E_s[K_s] is retained.
Do not differentiate the event or claim Ward on a
restricted law: restriction is AFTER the exact
original signed Ward assembly. Both moving marks,
all untreated plaquettes and all coherent
connections remain. This pays a defined actual
part of L5.b's existing integral. It is stronger
than PM23's auxiliary obstruction alone, but does
NOT bound the remaining non-large-escape sector
below log2 by any positive common reserve. In
particular PM25b is an upper bound on action
improvement, not a lower bound on physical
contrast. No assumption that the true slow
witness is concentrated on helices or on the
excluded set. The complete remaining collective
response and common L5.c constant remain OPEN.
No new mandatory gate; direct TG143/P.408 OR
routes remain. Defining SU2 only; all-group anchor
and dense-family/acceptance guards unchanged.
Both Clay flags false.

Evidence: local single-thread Python/SymPy
[checker](../../scripts/check_ym_coherent_angular_escape.py),
59,821 exact assertions PASS, executed Git blob
5dec4b48d21b7939ef0c664260515c420b66fdef.
Literal quaternion plaquette/connection identity,
noncommuting connection orbit Fourier coefficients,
root-gauge covariance, finite signed-coordinate
Haar-permutation weight identities with frozen
quaternion connections, and exact algebraic helix
quarter-turn controls. The finite Q8 permutation
experiment is not continuous SU2 equilibrium
sampling; the Haar change-of-variables and covering
bounds are analytical. Scalar Lean identities
source-written, kernel unavailable locally.
No CI, master mutation or independent acceptance.


## PM28–30. Exact paired-layer angular integration of the original signed covariance

15 December 2026. Entry 18a041c1, mergeable on inspection.
Continue PM18/20, PM25–27, TG149–151 and the actual TG143/P.408
receiver. Standard Stiefel-frame Haar disintegration, Fourier
integration, modified Bessel functions and replica covariance
identity are prior mathematics. Preserve Wilson DOI
10.1103/PhysRevD.10.2445, Luscher DOI 10.1007/BF01614090,
Balaban, JMD, donor and reviewer provenance. New DASHI
application: a common-angle two-replica rotation on an actual
parallel-link layer, including DIFFERENT frozen exteriors,
and exact integration of the full signed physical covariance
on its orbit. No gap claim or new compulsory criterion.

### PM28. Full original pair geometry, not a same-exterior covariance

Use defining SU2 and the PM25 nonaliased periodic parallel
layer. Take TWO independent copies of the complete original
Wilson law at the same s,beta. Freeze their respective
complements, not a common exterior. Use any fixed rooted
frame of the non-i links in each copy as in PM25. If a
gauge-equivariant coupled chart is desired, align the second
frame by an auxiliary independent Haar SO(4) rotation O.
Under independent changes T1,T2 of the two root frames this
alignment transforms as O -> T1 O T2^(-1); Haar invariance
gives the same augmented law. The computations below hold
for each fixed alignment and the original complement.

For each paired unit quaternion q,r at a layer site, write
d=q dot r, alpha=sqrt((1+d)/2), gamma=sqrt((1-d)/2),
u=(q+r)/(2 alpha), v=(q-r)/(2 gamma). Except at the
Haar-null collinear sets, (u,v) is an orthonormal 2-frame
and q=alpha u+gamma v, r=alpha u-gamma v. Under product
Haar the conditional frame given d is the invariant
probability on the Stiefel manifold V_2(R^4), by simultaneous
SO(4) invariance and transitivity. Its right SO(2) frame
rotation preserves that law; this follows also by realizing
the frame as the first two columns of a Haar SO(4) matrix.
Apply the same angle theta to all frames in the layer:

 u_theta=cos(theta)u+sin(theta)v,
 v_theta=-sin(theta)u+cos(theta)v.

Reconstruct the two quaternions with the same alpha,gamma
and return to their respective original link frames.
This is a group action on the pair layer, preserving the
complete reference product Haar, with the frozen exteriors
unchanged. The collinear sets may be left fixed. No
independence of the interacting layer spins is asserted.

Each affected plaquette is bilinear in two layer links,
as in PM25, with its own actual frozen SO(4) connection.
Each rotated link is linear in cos(theta),sin(theta).
Consequently the COMPLETE two-copy log action is exactly

 A_pair(theta)=A0+B cos(2 theta)+C sin(2 theta).

This does not need equal exteriors, alignments, or regular
field approximation. If rho=sqrt(B^2+C^2)>0 choose theta0
with (cos(2 theta0),sin(2 theta0))=(B,C)/rho. Then in
phi=theta-theta0 the action is A0+rho cos(2 phi).
At rho=0 choose an arbitrary origin; angular law is uniform.

### PM29. Integrate the complete signed physical product

Let mu_pair be the actual product of the two complete
normalized Wilson laws. For an integrable pair observable F,
define its orbit average P_s F by

 P_s F(x) =
   integral F(T_theta x) exp(A_pair(T_theta x)) dtheta /
   integral exp(A_pair(T_theta x)) dtheta,

where the integrals are over the full circle. This is
invariant along each orbit and is the conditional
expectation onto the invariant sigma-field for the actual
Gibbs pair measure. Proof: for any bounded invariant G,
integrate G P_s F against mu_pair, first average its density
over the reference-Haar-preserving rotations T_theta,
then use the displayed ratio and change variables back.
The integral equals E_mu_pair[G F]. This proves the
conditional expectation assertion without a separately
normalized physical source or independent-layer hypothesis.

At fixed s, use the actual PM18 W=W_E-R_s W_M and
compensated stress K=K_s. Set

 F=(W(q)-W(r)) (K(q)-K(r))/2.

All exterior variables in these expressions belong to
their respective copies. Then E_mu_pair F=Cov_s(W,K)
EXACTLY, with no outer conditional-covariance remainder.

For the PM18/20 admitted finite Peter-Weyl marks on SU2,
F restricted to the orbit is a real finite trigonometric
polynomial. Matrix coefficients are polynomials in the
unit quaternion coordinates; the PM17 SU2 stress is also
polynomial at fixed s,beta. Its degree may grow with the
mark inventory. Expand in the origin at maximum action:

 F(theta0+phi)=a0+sum_(n>=1)(a_n cos(n phi)+b_n sin(n phi)).

Write I_k for the modified Bessel function of integer order,
with I_k(rho)=(1/(2pi)) integral exp(rho cos t) cos(k t) dt.
The exact actual conditional signed response is

 P_s F = a0 + sum_(k>=1) a_(2k) I_k(rho)/I_0(rho).   (PM29)

Every sine coefficient and every odd-frequency cosine
coefficient cancels exactly, including contributions
from the cross terms of the complete product F. This
cancellation does not apply to separately taking absolute
values of W or K before their product. No assumption
that the marks themselves are center-neutral is required
for the cancellation of odd frequencies; the density is
pi-periodic. The a_(2k) are signed. Positivity of their
Bessel multipliers is not positivity of the covariance.

For rho=0 the formula is just a0. The expression is
independent of which maximizing angle modulo pi is chosen.
Under changing the base point of an orbit, the phase-
centered even coefficients and rho are invariant.

### PM30. Exact thermal correction and physical receiver

The even peak value is
 F_peak=(F(theta0)+F(theta0+pi))/2=a0+sum_(k>=1)a_(2k).
For rho>=0 the nonnegative Bessel coefficients satisfy

 0<=1-I_k(rho)/I_0(rho)
    <= k^2(1-I_1(rho)/I_0(rho))
    <= 32 k^2/(1+rho).                              (PM30a)

The first inequality uses I_k>=0 from the ordinary
power series and I_k<=I_0 from the integral. The middle
inequality follows pointwise from
1-cos(kt)<=k^2(1-cos t). For the last bound, rho<=1 is
immediate. For rho>=1, on [-pi,pi] use
1-cos t>=2 t^2/pi^2 and 1-cos t<=t^2/2.
The numerator integral for 1-I_1/I_0 is at most
e^rho integral_R (t^2/2) exp(-2rho t^2/pi^2) dt.
The denominator is at least 2 e^(rho-1/2)/sqrt(rho)
by restricting to |t|<=1/sqrt(rho). Their ratio is
at most e^(1/2) sqrt(pi) pi^3/(8*2^(3/2)*rho),
which is <16/rho and hence <=32/(1+rho).
Therefore the precise conditional error is bounded by

 |P_s F-F_peak|
   <= (1-I_1(rho)/I_0(rho)) sum_(k>=1) k^2 |a_(2k)|.
                                                            (PM30b)

One can retain the signed coefficients with their exact
multipliers instead of charging this upper error. No
uniform bound on the weighted coefficient sum at physical
scale is asserted.

There is also a uniform conditional angular gain law:
with D_ang=rho(1-cos(2 phi)), for 0<=t<1,

 E[exp(t D_ang)|orbit]
   = exp(t rho) I_0((1-t)rho)/I_0(rho).

The same elementary Gaussian comparison gives
c/sqrt(1+rho)<=exp(-rho)I_0(rho)<=C/sqrt(1+rho),
hence E exp(t D_ang)<=C'/sqrt(1-t), uniformly in rho.
This improves the gain bound for this adaptive pair
orbit without a covering net, but is NOT a claim
about gain under all possible adaptive rotations.

Apply PM29 on the actual PM18 last-passage interval,
with exactly the original scalar epsilon=D_beta/16.
No derivative of the orbit projection is taken; it is
used pointwise in s AFTER assembling the signed Ward
identity. Thus

 integral_(s1,s2) E_mu_pair[P_s F]/
                [4s(E_s+epsilon)] ds = log 2.

The existing PM27 screen can be retained by first
removing the pairs on which either copy lies in Bad_a.
Its error, even after applying P_s, is superpolynomial
on the same fixed-p mesh-first guard, by conditional
expectation contraction in L1 and the PM27 caps.
Do not assume Bad_a is constant on this new orbit.
The unscreened polynomial formula is equivalent to
the screened integral up to its existing o_mesh(1).
No change of physical denominator, source, or period.

Forward: original pair Haar action, actual full two-copy
Wilson interaction, exact coherent angular integration.
Shared: cancellation of all non-even-cosine harmonics
of the full signed covariance, and an exact Bessel-
weighted residual, with conditional peak correction.
Backward: same strict upper reserve below log2 or
direct TG143/P.408 OR route. No sign or physical-relative
bound for the surviving even coefficients has been proved.
In particular, large rho suppresses angular fluctuations
but does not suppress F_peak. Small rho is not necessarily
rare, and the invariant covariance cannot be discarded.
The common per-group strict L5.b/c estimate is still OPEN.
The construction is defining SU2 only, not all-group
coverage, and the existing finite-span/smear admissions
are retained. Both Clay flags false.

Local execution:
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
python scripts/check_ym_paired_layer_orbit.py
59,023 exact rational assertions and 280 floating
Fourier diagnostics PASS. Executed Git blob
2a6b0552ca55b662500bd980068c2bc91783d727.
Actual periodic side-three four-dimensional SU2
quaternion plaquette and full compensated stress algebra,
two independently specified frozen exteriors, exact
frame rotation/group identities, finite orbit
normalization, and independent angular quadrature versus
scaled Bessel ratios. The fixture marks are finite
algebra controls, not calibrated BC5 data; numerical
diagnostics are not certified enclosures or continuous
Wilson equilibrium sampling. Scalar Lean identities
source-written; Lean/Agda unavailable on local PATH.
No CI, master mutation or independent acceptance.


## PM31–33. Drell–Yan TRBD weld: exact stress-visible angular quotient

15 December 2026. Entry cb94e7f2. Continue PM28–30, PM17–20,
TG115 BW4, TG116 WT1–6 and original TG143/P.408. Reuse the
repository's DrellYanRatioCancellationBoundaryExact,
DrellYanStrictLogLinearSubspaceReceipt and
Physics/Foundations/CoarseObservableFactorisationBidiExact:
the shared mathematical principle is exact consumer-relative
projection in the correct metric, with separate residual and
normalization obligations. See also
Physics/YangMills/YMClayCMSDrellYanEmpiricalContactBoundaryExact
for the empirical firewall. No collider result or PDF
factorization is imported as a pure-gauge theorem. Ordinary
conditional expectation, weighted regression, Fourier analysis
and compact Haar Ward identities are prior mathematics.
Preserve Wilson/Luscher/Balaban, JMD, donor and reviewer
attribution. New source-specific application: the full SU2
compensated stress has a uniformly five-dimensional angular
consumer space on the actual PM28 pair orbit, regardless
of mark complexity; exact conditional projection and
explicit concentration hierarchy for its nonconstant response.

### PM31. Forward: exact degree of the complete stress consumer

Use the actual defining SU2 PM28 orbit with two distinct
frozen complements. For each copy, every affected plaquette
contains exactly two rotating links, and each link on the
selected layer is linear in cos(theta),sin(theta).
Thus z_e=sum incident weighted traces is of degree <=2.
For e on the layer, its weighted staple r_e is linear
in the rotating link coordinates; for e outside the layer,
r_e is of degree <=2, including all exterior stars.
PM17 has no residual normal or Casimir correction in
defining SU2, so

 Q_e=2 B_e (B_e-z_e)-|r_e|^2+z_e^2.

It follows that the complete K=sum_e a_e Q_e/(2B_e+3)
has degree <=4 on each copy and hence on their difference.
The denominators are deterministic at each fixed s,beta.
The simultaneous theta -> theta+pi negation of the selected
layer in each copy preserves all original plaquette traces.
For e on the layer its staple changes sign; for other
e every affected staple contains two changed links and
is unchanged. Thus Q_e is pi-periodic. The original
rooted frame translations and fixed auxiliary alignment
preserve these degree and parity claims.

Phase-center at the PM28 action maximum theta0, and set
t=2(theta-theta0) modulo 2 pi. With rho=sqrt(B^2+C^2),
the actual pushforward orbit measure is

 dnu_rho(t)=exp(rho cos t) dt/(2 pi I_0(rho)).

For rho=0 any phase may be chosen. Write k=Delta K,
w(t)=[Delta W(theta)+Delta W(theta+pi)]/2 on the
two preimages of t; the latter average is necessary
even if the transported mark is not center-neutral.
Then

 k=k0+k1 cos t+l1 sin t+k2 cos 2t+l2 sin 2t.    (PM31)

No uniform limit or approximation has entered. These five
basis functions are a consumer space for the entire
compensated stress, not for the complete mark or a physical
transfer eigenspace. Each separate exterior star satisfies
the same degree bound. Higher harmonics of Delta W need
not be small.

### PM32. Shared requirements: exact original weighted projection

For each orbit let E denote nu_rho expectation. Put
b_n=I_n(rho)/I_0(rho), including b_0=1. Define the centered
four-vector

 h=(cos t-b1, cos 2t-b2, sin t, sin 2t).

The two cosine and the two sine blocks of Gamma=E[h h^T]
are orthogonal by evenness of the ACTUAL orbit density.
With i,j in {1,2}, their exact entries are respectively

 Gamma_c(i,j)=(b_|i-j|+b_(i+j))/2-b_i b_j,
 Gamma_s(i,j)=(b_|i-j|-b_(i+j))/2.

Every finite rho gives a strictly positive density on the
circle, hence both blocks are positive definite (a zero
linear combination of the centered trigonometric modes
would be identically zero). Set m=E[(w-Ew)h] and
c=(k1,k2,l1,l2). Then the complete PM29 covariance product
satisfies EXACTLY

 E[F|orbit]=(Ew Ek+c^T m)/2.                    (PM32a)

This includes the invariant product Ew Ek, not just the
conditional covariance. The optimal weighted mark receiver
is Ew+h^T Gamma^(-1)m. Its centered squared norm is
m^T Gamma^(-1)m <= Var(w), with the discarded norm paid
by orthogonal Pythagoras. No inverse needed to evaluate
c^T m; exact acquisition may use the four moments directly.
Do not replace Gamma by uniform Fourier orthogonality:
the Gibbs density mixes same-parity frequencies, including
high mark harmonics into these moments. This is precisely
the DY TRBD correction: the metric is source-determined,
not a fitted subtraction or assumed small complement.
The unweighted odd part under theta->theta+pi is invisible
because k is invariant and the density gives both preimages
equal weight. No new physical Markov kernel.

For smooth periodic w, the two sine score moments also
have the exact Ward transport at rho>0:

 rho E[w sin t]=E[w'],
 rho E[w sin 2t]=2 E[w' cos t-w sin t].

The first identity follows by integrating d(w exp(rho cos t)),
the second by applying the first to w cos t. These involve
the actual moving mark's orbit derivative, not a new
uncontrolled derivative of the physical normalization. At
rho=0 retain the original moments, do not divide by rho.

### PM33. Backward: exact signed jet budget, no unjustified reserve

Write xi=1-cos t. The exact nonconstant stress relative
to the orbit peak is

 k-k(0)=-(k1+4k2) xi+(l1+2l2) sin t
           +2 k2 xi^2-2 l2 xi sin t.             (PM33a)

This combines signed coefficients BEFORE bounding.
The first two coefficients are the second and first
peak derivatives, respectively (with the xi coefficient
as displayed). In particular, they need not separately
equal the corresponding action derivatives; the signed
compensated stress is not the log density.

For p=1,2,3,4 put

 C_p=max(4^p,
    2^p exp(1/2) pi^(2p+1) Gamma(p+1/2)/2^(2p+3/2)).

The same PM30 Gaussian comparison gives
E xi^p <= C_p/(1+rho)^p. Indeed rho<=1 follows
from xi<=2; for rho>=1 use 2t^2/pi^2<=xi<=t^2/2
on [-pi,pi], extend the numerator integral to the
real line and restrict the denominator to
|t|<=1/sqrt(rho). Also exact angular integration
by parts gives E sin^2 t=b1/rho for rho>0, hence
E sin^2 t<=min(1,1/rho)<=2/(1+rho), with rho=0
handled by the uniform distribution.

Subtracting an arbitrary constant does not change
variance, and Var(k)<=E|k-k(0)|^2. The triangle
inequality and sin^2 t<=2xi yield the full bound

 sqrt(Var(k)) <=
 |k1+4k2| sqrt(C_2)/(1+rho)
 +|l1+2l2| sqrt(2/(1+rho))
 +2|k2| sqrt(C_4)/(1+rho)^2
 +2|l2| sqrt(2 C_3)/(1+rho)^(3/2).               (PM33b)

Call the right side J. This pays the conditional
angular covariance in the exact sense

 |c^T m|<=sqrt(Var(w)) min(J,sqrt(c^T Gamma c)).

In the displayed inequality the exact sqrt(c^T Gamma c)
equals sqrt(Var(k)), so the min is redundant analytically;
J is useful as an explicit peak-jet envelope without
subtracting nearly equal Bessel ratios. Retaining the
signed c^T m is stronger than either unsigned estimate.

The exact physical PM18 crossing, after the PM27 error
if desired, now has the complete quotient expression

 integral_(s1,s2)
 E_orbit[Ew Ek+c^T m]/[8s(E_s+epsilon)] ds = log 2.

Use the full original orbit marginal, not a separately
normalized peak law. Both the invariant product and
the four weighted mark moments must be retained.
At fixed positive mesh-first endpoint denominator the
old PM27 screen still costs o_mesh(1) by conditional L1
contraction. No derivative of the orbit projection or
screen occurs. No assumption that rho is uniformly large,
that its stress jets are bounded after physical calibration,
or that Ew Ek vanishes. PM33b is a genuine conditional
bound but its integrated physical relative size has not
been established. An arbitrary constant k with w constant
on a given orbit has all four centered moments zero but
nonzero invariant product. Therefore angular concentration
or zero residual variance alone is not a strict reserve,
just as ratio agreement alone does not certify absolute
components in the original DY owner. This is not a
counterexample to Wilson mass gap. No new compulsory
criterion, no collider authority imported, no group or
dense-word scope expansion. L5.b/c OPEN; both Clay
flags false.

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
python scripts/check_ym_orbit_stress_projection.py:
146216 exact rational/symbolic assertions and 153 floating
von Mises diagnostics PASS. Executed Git blob
b700a38769ba543454d4497da3bf5fc7386673fa.
Literal side-three four-dimensional Wilson plaquettes
and all local stress stars, three distinct layer/coupling
fixtures with two independent prescribed exteriors,
exact five-mode interpolation verified at independent
rational angles, exact positive finite weighted projections,
signed peak jet identity and numerical angular Ward/moment
diagnostics. These are not continuous equilibrium
sampling or certified numerical enclosures. Lean scalar
source written, local Lean/Agda unavailable. No CI,
master mutation or independent acceptance.


## PM34–36. LHC/CMS source-coherent signed consumer and full replica affine charge

15 December 2026. Entry 8e113711, mergeable on inspection.
Reopen the original repository donors
Physics/Foundations/CMSCoarseObservableContactBidiExact,
CoarseObservableFactorisationBidiExact,
Docs/archive/domain-notes/CMSPhotonuclearBridge.md,
Docs/PenguinDecaySourceCoherenceLaw.md and
Physics/Closure/ColliderChiSquareScopeMatrixExact.
The frozen CMS-SMP-20-003 below-Z t43/t44 numerical
comparison is bounded empirical contact, not a proof of
the pure Yang-Mills gap or an accepted strict-pass receipt.
The LHCb source-coherence law prevents cross-lane
normalization and the photonuclear notes motivate a
defect-channel consumer, not a QCD theorem import.
No direct researcher correspondence asserted.
Mathematical donors: existing
[NativeReplicaConnectedCancellation](YMClayNativeReplicaConnectedCancellation20261202.md),
[NativeReplicaConnectivityAB](YMClayNativeReplicaConnectivityAB20261202.md),
TG146/TG151, PM17, PM28–33; standard Walsh characters,
finite-field linear algebra and positive satisfied-
constraint expansion (random-cluster-type representation).
Wilson/Luscher/Balaban, JMD, reviewers and prior donor
attribution preserved. New application: full original
replica charge row-space selection, sharper than mere
geometric connectivity, and consumer-relative quotient
on its actual signed affine fibres. No physical gap claim.

### PM34. Full original forward pair geometry, all raw links

Take two independent copies of the entire original finite
Wilson law with the same source, s,beta, period, and Haar
reference. For every raw link e condition on its unordered
pair of group values, choosing a measurable ordering, for
example lexicographic ordering in a faithful compact
matrix embedding. On ties use a redundant independent
uniform orientation. Reference-Haar conditional signs
are independent uniform bits; the Gibbs density changes
their conditional joint law. Work in the original raw
coordinates, with no common-exterior, simultaneous-gauge
or angular-chart assumption. The conditional unordered
readout itself need not be gauge invariant under independent
replica gauges. Integrating its literal marginal gives
back the original gauge-invariant observable expectation.

Write the two actual representation matrices as
M_e+sigma_e D_e and M_e-sigma_e D_e where M_e and D_e
are their half-sum and half-difference for the chosen
ordering, sigma_e in {-1,+1}. Reversed links use
adjoints. The expressions at either sign are the actual
original group matrices, not independently varied matrices.
A nonaliased Wilson plaquette is multilinear in its four
matrices or adjoints. The pair sum of its two traces has
only even Walsh characters, of degrees 0,2,4:
odd terms cancel because every sign is reversed in the
second copy. Thus the complete conditional sign density is
proportional to exp(sum_(H) J_H chi_H(sigma)), where H
ranges over even two- or four-link subsets of original
plaquettes; combine repeated H if desired. Coefficients
J_H are real and depend on the actual unordered pairs
and couplings. No ferromagnetic sign assumed. The constant
is retained in the conditional partition/marginal.

For defining SU2 the complete PM17 compensated stress
is a sum of expressions 2B_e(B_e-z_e)-|r_e|^2+z_e^2
times deterministic coefficients. Each z_e term is a
plaquette trace; each staple term has three raw links.
Products in z_e^2 involve at most two incident faces
sharing e, hence at most seven distinct raw links;
the squared staple term has at most six. Thus the
complete difference Delta K=K(q)-K(r) has only odd
Walsh supports T with |T|<=7. This is a local support
bound, not a bound on the number of modes or their
coefficients in a growing volume. The complete
Delta W=W(q)-W(r) has only odd supports S (possibly
large), by global replica exchange. These are actual
original PM18 moving-mark products at fixed s, with
R_s,epsilon and all calibrations held at their original
values. No positivity of the individual Walsh coefficients.

### PM35. Exact affine charge selection, not connectedness alone

For each even nonempty H write, exactly,

 exp(J_H chi_H)=exp(-|J_H|)
 [1+(exp(2|J_H|)-1) 1_(chi_H=sign J_H)].

Discard J_H=0 terms. Expand the product over activated
rows A. For fixed unordered pairs, the activation
weight is proportional to

 product_(H in A)(exp(2|J_H|)-1) * 2^(-rank A)

for consistent affine rows, and zero otherwise.
Indeed uniform signs have probability 2^(-rank A)
to meet the consistent constraints; the common
exp(-sum |J_H|) cancels from the conditional
activation law. Equivalently given the signs the
rows activate independently only if satisfied, with
probability 1-exp(-2|J_H|). No unconditional
independent-activation or sign assumption.

Identify sigma_e=(-1)^x_e and masks H with row vectors
over F2. The active constraints are A x=b, with b_H=0
for J_H>0 and 1 for J_H<0. At fixed consistent A,
the actual conditional signs are uniform on x0+ker A.
Consequently for any charge U,

 E chi_U = (-1)^(U dot x0) if U in row(A), else 0.

Proof: average on ker A, pairing with a kernel vector
having nonzero dot product with U whenever U is not
in its annihilator row(A). Every row is even, so odd
single-replica differences have zero conditional mean.
However their product can survive. The exact contribution
of Delta W times Delta K is

 sum_(S,T odd) w_S k_T
       1_(S xor T in row(A)) (-1)^((S xor T) dot x0).

Ordinary active hypergraph connectivity is only a
necessary condition for some charges. Row-span is
strictly sharper: a connected four-link constraint
H={1,2,3,4} alone cannot transmit U={1,2}, although
U has even parity and lies wholly inside the one
connected component. The parity rule within every
component follows because each active row is even
and supported within one component, but even
component parity need not imply row-span membership.
Frustrated inconsistent active sets have zero weight;
consistent negative rows retain their actual signs.
This is not the same expansion as the previous
plaquette-factor minimum in the native replica owner;
no comparison of their activation probabilities assumed.

The precise CMS-style weighted consumer quotient on
this fibre is the quotient of F2^E by row(A).
Choose one solution x0 and one representative per
coset C. Define

 W_C=sum_(S in C) w_S (-1)^(S dot x0),
 K_C=sum_(T in C) k_T (-1)^(T dot x0).

On x=x0+y the restriction of each character is its
displayed phase times chi_C(y); distinct cosets give
orthonormal characters on ker A. Hence

 E[Delta W Delta K | unordered,A]=sum_C W_C K_C,
 E[|Delta W|^2 | unordered,A]=sum_C |W_C|^2.

Changing x0 inside the fibre multiplies both aggregates
in a coset by the same sign, leaving their product and
norm unchanged. The exact minimal character-subspace
consumer projection retains only the cosets with
K_C nonzero (or their complete joint inventory for
multiple declared stress consumers). Other cosets
contribute exactly zero. A further scalar projection
onto K itself is possible for a single scalar pairing;
no claim of global minimal dimension or efficient
acquisition of an arbitrary exponentially large W.
Sparse K supports do not bound the sizes of the W
cosets or the signed aggregate.

### PM36. Backward: consume on the complete physical carrier

The independent pair covariance identity gives, at
each actual s on PM18's last-passage interval,

 Cov_s(W,K)=(1/2) E_(unordered,A) sum_C W_C K_C.

The complete original unconditional marginal of
unordered pairs, including the full sign partition,
is essential. Thus the actual crossing is

 integral_(s1,s2)
 E_(unordered,A) sum_C W_C K_C /
              [8s(E_s+epsilon)] ds = log 2.

This is a full-source alternative evaluation of PM29
and PM32, INCLUDING their invariant product after
recombination, not an independent second subtraction
or a bound on that product separately. The angular
and affine projections are not asserted to commute.
PM27 screening remains a superpolynomial error if
applied to the complete product before disintegration,
with its existing caps and mesh-first denominator;
screening can alter the separate Fourier supports,
so use the unscreened exact representation plus that
error if needed. No varying regularizer or new law.

The sharp necessary forward charge for each pair
(S,T) is now actual incidence row-span, rather than
ordinary connectivity. Backward visible tests are
only the coset-aggregated stress supports (local T
odd, |T|<=7 at defining SU2 scope). The signed
aggregate in those cosets must still be bounded
relative to the actual late physical denominator.
For example, the direct absolute upper envelope
sum_(S,T)|w_S k_T| Pr_A(S xor T in row(A)|unordered)
is exact as an upper bound but need not be small,
and can discard the very cancellations being sought.
At weak coupling there is no established physical
row-span suppression, no estimate on the weighted
coset amplitudes after the physical calibration, and
no positive strict reserve. The earlier ordinary
connectivity bound does not pay this residual.
No independent new compulsory gate; PM18 and direct
TG143/P.408 remain alternatives. Sign expansion
PM34–35 works for any faithful unitary Wilson
representation; the explicit stress support proof
here is defining SU2 only. No continuum, dense-family
or all-group promotion. L5.b/c OPEN; both Clay flags
false.

Local execution:
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
python scripts/check_ym_replica_affine_charge.py
526147 exact rational/integer assertions PASS.
Executed Git blob cb687cfb322ce7e137a96984efb7277fc2e982b7.
Two literal SU2 plaquettes sharing a raw link, Q8
orientation fixtures, exact Walsh coefficients of the
two-copy action and partial two-face compensated star;
signed two-/four-row Gibbs fixtures with frustration,
every character moment under the positive expansion,
affine rank and coset aggregation/norm checks.
The local star fixture is not a full equilibrium test
or proof of a uniform physical bound. Analytical
support bound covers all original stars by their
incidence. Lean scalar source written; no local
Lean/Agda executable. No CI, master mutation or
independent proof acceptance.


## PM37–39. Collider estimate and actual signed affine return

See [original CMS/Higgs BIDI and signed affine return](YMClayP408ColliderSignedReturn20261215.md).
The frozen CMS estimate is unchanged; conditional covariance holdouts
diagnose simple normalization/slope responses without a new fit promotion.
The existing Higgs Gram/Hessian comparison requires a determinant-direction
correction and an independently computed physical pole residual.
For the actual PM36 sign law, partial outside activation and signed
coset aggregation give the exact reference-plus-return formula PM39;
disjoint net charge combinations cancel from the correction numerator
and an independent pivotal row has conditional probability tanh|J|.
The full original physical crossing still needs a strict bound on the
reference plus signed return; no new compulsory gate. Both Clay flags false.


### PM40–42: actual common-action Higgs/radion and Wilson response

[Analytical owner](YMClayP408CommonSourceHiggsReturn20261215.md).
Original E6 #1106 / #1241 Robin scalar source at its conditional
short physical interval: fixed-mean generated potential
F-e^2|grad W|^2/6, compulsory mean shift, exact leading
Schur tail and actual numerical Ritz pole. Original 10 TeV
scale comparison yields 601.799834 GeV homogeneous and
601.812858 GeV 16-mode Ritz, wrong-direction tiny correction.
Minimal KK Weyl scalar/radion portal derived from SAME bulk
and boundary source, conditional norm ~4.94e-8 GeV^2,
insufficient at fixed diagonal blocks. No parameter retuning,
actual common action, vacuum, metric and physical Higgs pole
remain open. W56/GRQFT exact conditional susceptibility
transfer to actual nonincident Wilson sign colour: complete
stress degree <=2, biased single/pair Gram and exact signed
conditional response; outer product remains. 360 mixed
local checks PASS, executed blob
ec25ea206667a8f5e899779b9bc1d0b231c10548.
No kernel, full physical interval enclosure or continuum
bound. L5.b/c OPEN; both Clay flags false.


### PM43–45: actual scalar threshold / independent boundary curvature / signed dominant pivot

[Analytical owner](YMClayP408BoundaryMatchingReturn20261215.md).
Actual restricted original heavy zero-mode MS-bar threshold calculated,
including quadratic and quartic coefficients, no scale chosen by data.
The boundary insertion in the original Robin form has a divergent
partial quartic at formal large momentum; full matching and loop
cancellations unproved. An allowed boundary invariant squared about
the original endpoint leaves the entire classical background and
first variation unchanged but changes the Hessian. Thus neither
original orbit nor common GR stress at that background fixes the
physical quartic. UV matching and actual common quantum action open.
PM45 conditional original Wilson dominant-character elimination
retains all signed XOR-shifted interactions and a quantitatively
bounded remainder. Exact conditional covariance and full conditional
comparison on a nonincident dominated colour; physical coverage,
surviving invariant interaction and physical denominator budget open.
10813 local checks PASS, executed blob
f7ef6b8a99c46643fdaf4338faa7f247b092c8e6.
No kernel/CI or complete physical prediction.
L5.b/c OPEN; both Clay flags false.


### PM46–48: SI/source metric and actual gauge-orbit susceptibility

[Analytical owner](YMClayP408SIGaugeOrbit20261215.md).
Source complex kinetic normalization gives h=sqrt(2Z)vH t,
mW^2=gL^2 h^2/4, lambda_SM=C/Z^2; PM40 comparison Z=1/2.
SI conversion exact, physical kinetic and UV coefficients not supplied.
Partial heavy scale derivatives and Robin quartic divergence through
log order derived (quadratic, linear, log; not full beta function).
Actual flat pure-gauge two-copy star has dominant-character margin
-2beta-8s, robust on a positive gauge-orbit cap; raw dominant-pivot
coverage cannot be inferred from small curvature.
Actual field comparison |h-B R^2/2|<=R sqrt(B C) and independent
gauge orbit Haar chord integration give two-sided B^-3/2 annealed
susceptibility under stated weighted-deficit moment scope, exact
flat-star case. Not uniform exponential suppression, not a physical
relative bound on the signed product; gauge-quotient curvature
response and exterior collective term remain. 434 local checks PASS,
executed blob 8db5c073e8c17a9146f7d7b5d0934de3b1893601.
No physical UV match, kernel/CI or Clay promotion.
L5.b/c OPEN; both Clay flags false.


### PM49–51: original SI geometry / weak Schur / running / signed curvature chord

[Analytical owner](YMClayP408GeometryChordReturn20261215.md).
Verified original conditional b0 is radius, interval pi*b0, geometric
KK scale 197326980 GeV. Literal source-trace neutral Gram and
finite light Schur pole give conditional rho=1.000193854 at t=.0246.
Illustrative one-loop SM-only running from matched lambda=3 gives
IR .8632075; backward tree proxy .129 gives UV .0581941, no
independent physical match. PM51 exact common flat stress template
cancels on the two-copy single-link exchange including all 19
affected original stars. Remaining K1 bounded by R times
sum sqrt(2 B_f X_f), exact zero on fully flat touched stars.
Joint gauge-averaged F1 K1 susceptibility bounded by
2 sqrt(228) L_e sqrt(H_e) M_2(C) B^-2; actual coefficient
cost sqrt(B), not coupling-independent B^-5/2.
No witness-relative L_e or exterior term estimate, no anisotropic
moment extension. 1745 local checks PASS, executed checker blob
8ddbc5896e0c0c34deea4d33a441a9b5ab57ac8b.
No complete physical matching, kernel or CI. L5.b/c OPEN.
Both Clay flags false.


### PM52–54: original cubic matching and reflected signed physical return

[Analytical owner](YMClayP408ReflectedChordBidi20261215.md).
Original cubic coefficients 2,8 and heavy squares 8 give tree
subtraction -17/4 already paid in relaxed C=.75; no double
count. Euclidean composite-channel derivative kernel and
induced kinetic return; partial unretuned natural-scale
one-loop potential strictly increasing in t^2 on the branch,
so quantum vacuum and boundary matching must be solved together.
Correct leading neutral rho coefficient 8/25.
PM53 actual reflected half-local sign response equals
<f,J_I> in original physical endpoint norm, after integrating
opposite halves and assembling signed returns. Whole half-local
covariance pairs f against conditional mark-score covariance
plus centered exterior score times f. Cut collar, overlap and
full signed collective response retained. Relative norm bounds
remain unproved; no positive backward slow-band reserve
assumed. PM54 fixed positive transfer with growing pads refutes
raw Lipschitz-to-D bound as a consequence of bridge norm alone.
668 local exact/numerical checks PASS, executed blob
32e17659b898504800e72f50211c488ea4eb9a68.
No continuous Wilson integration, kernel, CI or full physical
matching. L5.b/c OPEN; both Clay flags false.


### PM55–57: complete cut Ward return / prefix acquisition / coupled scalar inverse

[Analytical owner](YMClayP408CutWardReturn20261215.md).
Actual cut spatial stars have one temporal staple on each half;
split half spatial score and common B, mixed tangent term -2 S+ dot S-.
Exact original Haar Ward integration cancels the mixed quadratic
return together with half score Laplacians for cut-independent marks:
Cov(W,Q/(2B+3))=Cov(W,X). Sum cut incidence gives linear spatial
and adjacent temporal plaquette score, not zero; all half-local
collective terms and actual normalization retained. Correlated
full-prefix sign martingale acquisition exactly avoids overlaps
using suffix-integrated odds and signed increments, not raw hybrid
paths. Clearance gives exact transport but no automatic relative
contraction; any beta^-p, p>0 would pay a common relative
last-passage coefficient, still open. Partial scalar inverse
Taylor target deltaA=-.50571548498, deltaC=-.73545147125
and distinct local-curvature target; neither is independent
physical matching. 1618 local checks PASS, executed blob
469a8af74cd6b7e46af044a2f64f21e566c02f33.
No full Wilson equilibrium, physical UV match or kernel/CI.
L5.b/c OPEN; both Clay flags false.


### PM58–60: temporal relative pressure / same-cut prefix weld / heavy vector source

[Analytical owner](YMClayP408TemporalPressureGaugeReturn20261215.md).
Actual SU2 log-beta electric Bessel score and polar relative transfer
give temporal PM4 pressure envelope on literal padded marked kernels.
Exact central-cut spatial plus adjacent temporal insertion; sign and
normalized 2B+3 accounting corrected. Full spatial multiplication norm
volume extensive and relative electric score unbounded; no generic
small full-space operator norm. Same-cut paired conditional martingale
replaces conditional covariance inside full half response, not added
again; factor 1/2 and exterior retained once. Original parity-even
heavy vector mass jets and partial Landau MS-bar threshold computed:
illustrative A=+.00463125, C=-.00347921, insufficient; actual fermion
mass/Yukawa and independent UV matching unpaid. 932 local checks PASS,
executed blob 6102e8687ee80cb921992b66580fc544d2791d9b.
Physical relative pressure and complete signed collective response
remain open; no new mandatory gate. L5.b/c OPEN, both Clay flags false.
No kernel, CI, physical UV or continuous Wilson qualification.


### PM61–63: joint cut pressure / signed spectral response / literal cubic matching

[Analytical owner](YMClayP408JointCutCubicReturn20261215.md).
Original central pad lengths and combined pressure envelope explicit;
coherent one-cut variation of spatial weight and both temporal
slabs gives exact derivative and joint finite-step pressure bound.
Signed velocity/acceleration reduced densities and exact squared
spectral-width/double-commutator/regularizer decomposition on
actual padded domains. No uniform relative pressure or sign claim;
full half-local/exterior return retained once. Updated partial
scalar+vector inverse A=-.51034673624,C=-.73197225697.
Literal first-Tits cubic Hessian rank-two characteristic factors
and conditional single-cubic heavy spectrum. At same MS-bar
matching scale, affine heavy Hermitian mass squares below scale
give nonnegative fermion quartic even for noncommuting matrices;
nonaffine Yukawa countercontrol retained. Actual physical 5D
fermion masses, source-normalized overlaps and independent
boundary match remain open. 453 local checks PASS, executed
blob 67cbfb5dd86ab2f2276eaaa7b91987dc19d901da.
No full equilibrium, physical UV matching or kernel/CI.
L5.b/c OPEN; both Clay flags false.
