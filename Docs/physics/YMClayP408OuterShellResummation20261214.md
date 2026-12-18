# TG177 — signed connected outer-shell resummation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry PR #1589
f018468a12648a17b57bb56c3de397fc3255d300. Reuse BA91–94, FG1–7,
JC1–5, P.408, TG143, TG172–173 and TG176; retain TG141 OG5. Standard
conditional expectation, martingale orthogonality, Gibbs differentiation
and the spectral positive/negative parts of a symmetric form. Wilson,
Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; Lüscher,
DOI 10.1007/BF01614090. Preserve donor, JMD, reviewer and meta-introspector
attribution under Docs/SourceAttributionPolicy.md. New DASHI synthesis:
triangular reindexing of the full moving-mark outer tangent and exact
signed endpoint shell budget. This does not prove physical attenuation.

## OS1. One original normalized law; exact signed shell assembly

At fixed cutoff and period use BA93's literal mu_s proportional to
exp(s A) mu_0, with A the full bounded spatial Wilson score and 0<=s<=beta.
Fix the raw calibrated marks throughout s. Use real and imaginary parts
for complex marks. Take a finite vector W of literal marks for the signed
filter, and a fixed real symmetric coefficient matrix T; a cross pairing
is encoded by symmetric off-diagonal entries, with the factor 1/2. On an
admitted common deterministic retained grid Q let

    Q_0 trivial <= Q_1 <= ... <= Q_L=Q,
    W_k=E_s[W|Q_k], A_k=E_s[A|Q_k],
    w_k=W_k-W_0, a_k=A_k-A_0,
    u_k=W_k-W_(k-1), v_k=A_k-A_(k-1).

The order is a deterministic rooted shell/coordinate revelation; neither
independence nor localization of the marginal Q law is asserted. If no
common grid is admitted for the signed placements use each placement's
own BA93-compatible filtration and sum with the original coefficients,
not an invented common conditional factorization. For the common-grid
case the complete outer part of the signed covariance is

    R(s)=E_s[w_L^T T w_L]=sum_k R_k(s),
    R_k(s)=E_s[u_k^T T u_k].                         (OS1)

This follows by tower orthogonality of unequal increments, for any
symmetric T, not a positivity assertion on R_k. Private covariance terms
are accounted for by BA93, not discarded at finite cutoff. The outer
part is the complete survivor in BA94's ordered limit.

## OS2. Both moving marks and the collective nonlinear return

Put c_k=Cov_s(W,A|Q_k), a vector. Differentiation on the same normalized
law gives dot W_k=c_k. The derivative of each R_k is exactly

    dot R_k=E_s[a_k u_k^T T u_k+2 u_k^T T c_k].       (OS2)

The term with c_(k-1) vanishes by conditional orthogonality. For k<L,

    c_k=E_s[c_L+sum_(l>k) u_l v_l | Q_k].             (OS3)

Indeed expand W-W_k and A-A_k into higher increments and residuals at Q_L;
products with unequal highest indices have zero conditional expectation.
Inserting OS3 in OS2, exchanging the finite sums, and using
sum_(k<l) u_k=w_(l-1), gives

    dot R = sum_k E_s[a_k u_k^T T u_k
                   +2 v_k w_(k-1)^T T u_k]
            +2 E_s[w_L^T T c_L].                    (OS4)

Equivalently the sum is E_s[a_L w_L^T T w_L] by the product martingale
increment. The first term includes the whole marginal likelihood; the
second carries every later-score/earlier-mark cross term; the final term
contains both moving-mark contacts. This is the original signed outer
cumulant and moving means in a shell order, with no absolute estimate of
a full cube pressure or independent normalized shell laws. In particular
it has not erased the magnetic interaction or the coherent neutral modes.

## OS3. Integrated signed shell budget with no number-of-shells factor

For any deterministic subset I of indices define the positive Gram

    Gamma_I(s)=sum_(k in I) E_s[u_k u_k^T].

For a contiguous I={i+1,...,l} this is E_s[(W_l-W_i)(W_l-W_i)^T], exactly.
For arbitrary I it is likewise the Gram of the sum of the increments.
Writing T=T_+-T_- with T_+,T_- positive semidefinite, fundamental theorem
of calculus and OS1 give

    int_0^beta sum_(k in I) dot R_k(s) ds
      = Tr T (Gamma_I(beta)-Gamma_I(0))
      <= Tr(T_+ Gamma_I(beta))+Tr(T_- Gamma_I(0)).    (OS5)

The stronger exact endpoint difference retains negative credit. No beta,
number of shells or score supremum multiplies this bound. It applies to
signed filters with actual fixed placement coefficients, not to adaptive
shell subsets depending on s. In particular any admitted coarser sigma
field Q_i can be compared to Q_L by one endpoint innovation Gram in each
law; if the displayed nonnegative budgets are o(D_j) on the witness then
that omitted integrated response is paid at the same relative scale.
No such physical estimate is asserted on the retained core. Even at a
zero total anchor R(0), individual shell values can cancel, so the
T_- Gamma_I(0) term cannot be dropped without a separate argument.

OS5 is useful for B2.1b/c because large, opposite derivatives need not be
bounded separately; it does not give a physical norm estimate from the
number or thickness of shells. The remaining B2.1a/b/c joint problem is
an upper bound on the actual signed endpoint Gram, or on its exact
integrated tangent OS4, in the existing P.408 rooted fixed-smear norm.
On the slow witness D_j>=c_w r^j, E_j/D_j<=f(v)+o(1); with
f(v)<(1-q)^2/(2q), Q_j(q)>=(1-q)^2 D_j/2. A common bound
[Q_j]_+<=C_w exp(-eta_G j+o_w(j)) contradicts r>exp(-eta_G).
This backward consumption is already TG143; no new receiver is added.

## OS4. Physical obstruction, tests, and reconciliation

The two-state positive symmetric transfer with eigenvalues 1 and
z=1-a^2 and a mark coupling the two eigenvectors has physical cell ratio
y=z^b with b=1/a integral, y->1. Its folded E/D=(1-y)^2/y->0; for fixed
q<1, Q_j(q)/D_j->(1-q)^2. The same transfer is entrywise strictly positive
in the symmetric/antisymmetric basis transform. Hence even exact shell
assembly, local transfer positivity, and full Markov information are
insufficient for a common rate. This is not a compact-simple Wilson
counterexample. Retain Maxwell, neutral-chain, MV8 and the shared-exterior
controls. No implication from conditional locality to collective mixing.

Local checker check_ym_outer_shell_resummation.py: 5071 exact assertions
PASS (positive changing finite laws, all unequal-index pairs, triangular
return identities, endpoint signed tail bounds, gauge-invariant Z2 cube
from all 4096 raw link assignments and slow transfer). Z2 is an algebra
control, not continuum Wilson integration. Executed Git blob
97afa6ff98a3537a65b1be91ad7f1e15eed14d1c. Local TG174 gauge parity checker
4597 exact assertions rerun (blob ec9c520e74d5597f0691a70b0ad77f8f37ee5081);
TG175 shared-plaquette checker rerun, 12 floating Haar diagnostics agree
within 3.63e-12, not interval enclosures (blob 3af52bf83489f0027fc2ae6d1e72a00612d351d8).
TG176 committed checker rerun: 1586 exact and 2400 numerical checks, blob
4430d876213b6099f4eb1476edce22b840ddb5de. Earlier local GP1–5 and SP1–5 are
not new physical gap estimates: GP admits free gauge-site parity and
shared Haar products only; SP is a conditioned shared-plaquette result
and rules out a universal 1/16 correlation premise, not the particular
root-star certificate. They remain local artifacts unless separately
committed. No fresh continuous full Wilson integration, kernel replay,
CI, independent acceptance or master mutation. B2/L5 OPEN; all 60 rows
and both false Clay flags retained. A0.1/A0.2/C1/G1, B1/B3 same-H at
conditional adopted scope, H04–06 and V01–04 unchanged.
