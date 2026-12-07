# Loewner / pleccative / 369 residual integration — 2026-12-07

## Source and scope

Eleftherios Theodosiadis, *Explicit Multi-slit Loewner Flows and Their Geometry*,
Computational Methods and Function Theory (2024), DOI
[10.1007/s40315-024-00567-y](https://doi.org/10.1007/s40315-024-00567-y);
[arXiv:2210.11396v2](https://arxiv.org/abs/2210.11396).
Theorems 6–7 and the single-slit hitting-time example are external analytic
prior art, not newly proved by DASHI. Classical Loewner–Kufarev, Koenigs,
Eisenstein, and polynomial theory retain their original attribution.
Directional/spider arithmetic prior art: Basrak (2010), Golden/von Eitzen
(2009), Aliaga-Rojas et al. arXiv:2512.05421; see original donor citations.
JMD / DASHI contribution: exact consumer/residual transport, signed
counterexample and symmetric specialization, not a claim of priority for
classical conjugacy or root-of-unity sums.

Stacked on original directional PR #1567 at c7b724cb22c6d03b9126d4a43127cadef72df749.
Owners: DirectionalMultisignResidualExact, BasrakPolySignThreeExact,
DirectionalAntipodalFiveCompletenessExact, ResidualAlgebraTransportExact,
ConsumerDescentMinimalObserverExact, FactorsThroughCompletenessExact,
PolySignBoundaryPhaseHistoryExact, EisensteinThreeSixSymmetryExact,
EisensteinC3FourierExact. JPlusOne369FibreCarryHyperformalismExact
distinguishes rechart/retained memory from arbitrary time evolution.
Original 3/6/9 depth fibre cardinalities are NOT identified with C3/C6/C9
angular rotation groups. E8 root charts remain separate without a genuine
operator intertwiner. No duplicate arithmetic, no CI or ESD changes.

## A. Radial source, exact equally weighted specialization

Let B=sum b_j>0, a real, m>=1, equally weighted drivers at all m-th roots of unity.
In the rotating frame the forward contracting autonomous vector field is
V(z)=z[ia-B(1+z^m)/(1-z^m)].
The root sum follows from the geometric series: the root moments are zero
unless m divides the exponent, when the moment is m. Set alpha=-B+ia,
beta=B+ia, k=beta/(B-ia), p=-2B/[m beta].
Then, normalized at 0,

    h(z)=z exp(p Log(1+k z^m))
    h'(z)V(z)=alpha h(z).

The disk has |k z^m|<1 so the log is the unique analytic branch with log(1)=0.
The displayed derivative identity follows by substitution, including at 0 by
continuity. The paper supplies the univalence / spirallike-domain and trace authority; no separate analytic criterion is asserted here. The unique normalized chart is
equivariant under C_m directly from its formula. In particular antipodal
equivariance holds for even m, not from C3 symmetry alone.

Phi_t=h^-1(exp(alpha*t) h(z)).
The full paper solution is f_a(z,t)=Phi_t(exp(-ia*t) z), not Phi_t alone.
The driving trace is Phi_t(zeta_j), subject to boundary extension.
In normalized chart, sample at Delta t: lambda=exp(alpha Delta t).
Phi_Delta(z)=lambda*z+c*(lambda-lambda^(m+1))*z^(m+1)+O(z^(2m+1)),
c=p*k=-2B/[m(B-ia)]. Thus leading geometric model residual is order m+1.
For nonzero a the real diameter crossings have phase-dependent offset and
local timing correction O(|z|^m); actual global crossing enumeration and
bounds must retain the paper's hypotheses. This is NOT a statement that
all spiroids are exact physical logarithmic spirals.

## B. Exact pleccative consumer and no-go

C on the original rational Eisenstein chart is top-minus-middle of the
representative (a,b,0), retaining the winning ray. Original all-chamber
theorem BasrakPolySignThreeExact.antipodalExact gives
x=C(x)-C(-x). The original coarse+fine encoding and lift1 supply exact
operation transport, and ordered phase histories reconstruct increments.

C(1+omega)=C(0)=0, but C(-(1+omega))=omega^2 and C(-0)=0.
Therefore no FactorsThrough C (C composed with antipode). The Agda bridge
constructs ConsumerNonDescentWitness and invokes the original blocker.
More strongly, for any real rho>0, x=epsilon*(1+omega) and y=0:
C(-rho*x)=rho*epsilon*omega^2 != C(-rho*y).
By the six order chambers C extends continuously and positively
homogeneously to real Eisenstein coordinates. A C3 phase step preserves C
(up to rotation), but an antipodal step does not descend.
For a genuine normalized radial chart and a!=0, at t=pi/|a|,
Phi_t(x)=-rho*x+O(|x|^(m+1)). Continuity and piecewise linearity of C
imply the same non-descent on sufficiently small positive epsilon.
This analytic consequence is source-mathematics, not kernel-certified.
Two ordered probes remain sufficient on the real chart by the same
six-chamber algebra, pending a real-carrier proof; rational proof is reused
without claiming a real complex flow preserves Q(omega).

For any admitted X↔Y chart and linear time action, the new Agda Chart
module proves conjugacy, identity, composition, equivariance, moving-driver
trace, encoded readback and encoded composition by the existing lift1.
Encoded identity is canonicalization, not identity on arbitrary invalid
pairs. The lossless pair is not the same as the single coarse ray.
J+1 here is an ordered next-step receiver; no automatic identification
with modular j or the original depth rechart is made.

## C. Chordal source / all root geometries

Q(z)=prod(z-k_j), P(z)=z Q(z)+4 sum_j b_j prod_{i!=j}(z-k_i).
Let v=w/sqrt(1-t), tau=-log(1-t)/2 for the forward inverse ODE.
Then dv/dtau=P(v)/Q(v). On a chart without poles, a primitive
K'=Q/P gives K(v(tau))=K(v(0))+tau. Exponentiating a suitably
normalized primitive produces the multiplicative charts for simple
roots; repeated roots require the additive chart and principal parts.
Backward solution applies -tau and input rescaling (1-t)^(-1/2).
Interlacing: P(k_j) has alternating nonzero signs, so at least n-1
distinct real roots in the gaps. Degree n+1 leaves only two excess
multiplicities, ruling out order >=4. Two double roots also cannot occur: each gap requires an odd-multiplicity sign-changing root and neither double root can supply one, so two doubles would require degree at least n+3. Thus the source classification is: complex
conjugate pair; simple real roots; one double real root; one triple real
root. Analytic h normalization, injectivity, boundary behaviour and
trajectory geometry remain paper authority pending machine proofs.
Exact examples: k=3,4,5 with b=1 give discriminants -7,0,9. With
k=(-2,2), equal b, P=z(z^2+8b-4), b=1/4,1/2,1 gives respectively
distinct real, triple, and nonreal pair.

## D. Proof/acceptance ledger (whole-paper)

| Gate | Status |
|---|---|
| Actual prior owner inspection | done at pinned base |
| Abstract lossless conjugacy and moving-input trace | Agda source written, not kernel checked |
| Rational antipodal non-descent and recovery | Agda source written using original proof; finite independent check |
| Symmetric radial vector field, derivative and coefficient | algebraic derivation + local exact symbolic checks |
| Root-of-unity sum | series proof + 74 cyclotomic moment checks |
| Chordal rescaling, polynomial identity, representative root geometries | algebraic derivation + six local exact fixtures |
| General unequal radial drivers | paper theorem; formal analytic chart supplier pending |
| All chordal analytic branches | paper theorem; partial fraction, log branch and univalence formalization pending |
| Real Eisenstein observer and all-flow signed counterexample | mathematical proof outline; real-carrier kernel work pending |
| Hitting-time asymptotic | paper example + local order reasoning; full formal bound pending |
| Existing phase history / J+1 receiver | proof source reused; actual complex sampled history intertwiner pending |
| Analytic Fourier/E8 operator receiver | not inferred; requires actual operator/domain intertwiner |
| Native Agda acceptance | no compiler available in current environment |

Next P0 sequence: (1) typecheck existing donor and new module with pinned
local Agda; (2) instantiate real/complex carrier, order-chamber observer,
chart on image, derivative, branch and inverse-function lemmas; (3)
prove normalized radial solution for arbitrary weighted roots including
nonautonomous rotation; (4) carry chordal partial fractions into all four
analytic cases, preserving domains and boundary limits; (5) prove
quantitative crossing residual and selected sampled J+1/phase/Fourier
intertwiner (not matching cardinalities). Reuse analytic owners before
creating replacement infrastructure. Exact Python script local equivalent
execution: PASS 74 cyclotomic moments, 6 chordal fixtures, 289 rational
states with 3 positive contractions and strict contracted antipodal collision.
The remote blob was not executed from checkout. No full-paper kernel
completion or real-flow native acceptance is claimed.

Commands:
python3 scripts/check_loewner_pleccative_residual.py
agda DASHI/Mathematics/CrossPollination/LoewnerPleccativeResidualExact.agda
(use the repository's pinned stdlib/include configuration).
