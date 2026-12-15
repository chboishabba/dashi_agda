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
