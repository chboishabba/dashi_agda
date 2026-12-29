# TG176 — relative-energy packet returns on the complete retained Wilson transfer

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589
f4c199873efcc6bdc045809e751fde62b4727731. Reuse TG173 EC1–4,
TG172 MV5–10, TG156 offset packet reopening, TG143 TB2–3, and P.408.
Standard Schur/Feshbach elimination, resolvent identity, geometric expansion,
polar decomposition and spectral calculus; Wilson DOI 10.1103/PhysRevD.10.2445,
Lüscher DOI 10.1007/BF01614090. Preserve donor, JMD, reviewer and original
source attribution per Docs/SourceAttributionPolicy.md. New deduction: relative
energy packet elimination with an arbitrary-order remainder in the original
marked norm, independent of the smallest positive transfer eigenvalue.

## PR1. Original ordinary-spin sector and relative resonance reopening

Use EC4's finite-rank positive cut Kc=S* S on the actual gauge-invariant
space, S=P C^(1/2) M, G=S S*, B=S H S*, for an admitted bounded Hermitian
slice multiplication H with norm F (including calibration). Keep Z=Tr K^N
from the original uncut law, N=2L, L=u+v+2b. Positive outer pads kill null
energies. The polar map identifies the positive spectral spaces of Kc and G.
On that space B=G^(1/2) Hhat G^(1/2) with ||Hhat||<=F. All statements use
this full B, including its off-block terms; do not replace it by a diagonal
mark. This is a finite-cutoff reduction of the original transfer, not a new
transfer or a numerical way of obtaining an unknown physical spectrum.

Partition the positive spectrum of G into packets in log(z) of width Delta,
with a common offset. A packet with center z0>0 has eigenvector isometry V,
G V=V D0, D0 diagonal positive, |D0-z0|<=eps z0 with eps=exp(Delta/2)-1.
Begin with any orthogonal retained projector P0 in the cut space; Q0=I-P0.
Diagonalize only the compression Q0 G Q0 on Q0. Reopen all its eigenvectors
with |c-z0|<g z0 into the retained space, for 0<eps<g<1. Call the resulting
projectors P and Q=I-P. Thus C=Q G Q has |c-z0|>=g z0; no assumption on
||C|| or ||Q G P||, and eigenvalues above AND below z0 are admitted. The
projectors depend on the packet. In particular this is not a common
truncation of ordinary-spin labels, and the reopened sector may be large.

Write X=P V, Y=Q V, A=P G P, J=Q G P, R=(z0-C)^(-1) on Q, T=z0-D0.
The exact equations are

    A X+J*Y=X D0,     Y=R J X+R Y T.

For every integer m>=1 put

    Y_m=sum_(k=0)^(m-1) R^(k+1) J X T^k,
    V_m=X+Y_m,
    E_m=V-V_m=R^m Y T^m.

In particular the retained pencil residual is A X+J*Y_m-X D0=-J*E_m.
Both signs and all repeated ordinary-spin returns are included; neither
positive nor negative denominators are dropped. The original induced
metric is V*V=I; the approximate metric is I-V*E_m-E_m*V+E_m*E_m.
The actual two-energy mark, on columns labeled by their original energies,
is approximated by V_m* B V_m, not by P B P. This construction depends on
the actual packet eigenspace; it does not prove existence of that packet.

## PR2. Energy-relative metric and full marked remainder

Since E_m lies in Q, its G-norm is its C-norm. For c>=0 outside the
reopened interval and m>=1,

    c/|z0-c|^(2m) <= (1+g)/(g^(2m) z0^(2m-1)).

This follows by monotonicity on each side of the interval. Also
||T^m D0^(-1/2)|| <= eps^m z0^(m-1/2)/sqrt(1-eps). Hence

    ||E_m|| <= (eps/g)^m ||Y||,
    ||G^(1/2) E_m D0^(-1/2)|| <= h_m ||Y||,
    h_m=(eps/g)^m sqrt((1+g)/(1-eps)).

The z0 powers cancel EXACTLY: no absolute-energy floor is required.
The retained pencil residual also has the relative bound

    ||A^(dagger/2) J* E_m D0^(-1/2)|| <= h_m ||Y||,

where A^(dagger/2) is the positive square root of the pseudoinverse of A.
Indeed positivity of G implies J A^dagger J*<=C (by minimizing the
quadratic form in the P component), and J kills ker A. This bounds the
retained residual in the natural quadratic-form norm, not an estimate of
its unweighted inverse on the entire retained space. The finite block normalized mark M0=D0^(-1/2) V* B V D0^(-1/2)=V*Hhat V and
M_m=D0^(-1/2) V_m* B V_m D0^(-1/2) have

    ||M0-M_m|| <= F h_m(2+h_m),
    ||V_m* V_m-I|| <= 2(eps/g)^m+(eps/g)^(2m).

Indeed G^(1/2) V D0^(-1/2)=V and its approximation differs by the bounded
error above; expand the two ordered mixed terms and their joint quadratic
return. This is an estimate on the complete signed mark after summing the
returns, not on independent Schur entries. No inverse of G is taken on its
null space. Neither a small eliminated-block norm nor an upper bound on
the number of returned labels appears.

## PR3. Original physical contrast and volume-free packet sum

For positive eigenvalues z_i write p_i=z_i^(2L)/Z, sum p_i<=1 by EC3.
For an actual packet pair put omega=log(z_i/z_j), s=4 sinh^2(b omega/2).
Its contribution to the slice contrast D is

    s exp((u-v) omega) sqrt(p_i p_j) |(M0)_ij|^2,

and to E the same expression with s^2. For |omega|<=nu let
s_nu=4 sinh^2(b nu/2). Restrict to pairs in the SAME packet. On each such
block replace M0 by M_m, retaining original eigenvalue weights, both pads
and the same Z. The sum of squared weighted amplitude errors for D is at
most

    s_nu exp(|u-v|nu) F^2 h_m^2(2+h_m)^2.

For E replace s_nu by s_nu^2. Proof: sqrt(p_i p_j)<=(p_i+p_j)/2;
M0-M_m is Hermitian; its row and column squared sums are at most its
operator norm squared. Sum the packet thermal masses, not packet norms.
The estimate is for the amplitude, and a norm difference is bounded by
its square root. It is independent of spatial volume except the explicit
mark calibration F. No signs of individual magnetic terms have been used.

The pairs split by a packet boundary have not vanished. For a uniform
common offset in [0,Delta), each pair with |omega|<=nu<Delta is split with
probability |omega|/Delta<=nu/Delta. Thus their average lost D and E mass
is at most nu/Delta times their respective near-band masses. An offset
can be chosen for the sum of the two nonnegative normalized losses, or
use offset-averaged observables. This is the TG156 reopening geometry on
the original pairs, not an independence assumption about spin labels.

## PR4. Ordered physical scaling and the genuine remaining interaction

At fixed physical period and fixed nu_phys>0 take nu=a nu_phys,
Delta=sqrt(a), fixed g in (0,1), and b a->tau. Then eps=O(sqrt(a)),
nu/Delta->0, s_nu bounded, exp(|u-v|nu) bounded at the fixed physical
period. With polynomial F=O(a^-k), choose a fixed integer m>2k; the
amplitude error is O(a^(m/2-k))->0. On the TB2 admitted witness the
mesh-first D is bounded away from zero for each fixed late index, so
this error is o(sqrt(D)). EC4's connected rare-representation error is
also o(sqrt(D)) there. No exchange of mesh and late limits is needed.
One may use a smaller fixed positive nu_phys for the near band. The
argument pays the off-resonant return approximation, including ordinary
spin sectors of large norm and arbitrarily low absolute eigenvalues. It
does not delete the true returns, which occur in V_m and M_m. It also does
not give an unconditioned absolute approximation to the far-band masses.
General temporally extended marks need their own normalized form bound.

The backward requirement remains TG143 TB3: on an actual slow witness
force a common positive compact-band share of D, or directly exclude the
slow spectral band. The remaining forward producer is the actual coupled
resonant packet response (including the reopened compression modes,
retained magnetic interaction, original marks and their induced metric).
The above approximation yields no sign for that response and no lower
bound on E/D. MV8, neutral-chain and massless controls remain admissible
negative tests; positivity and return convergence are insufficient. In
particular no claim that a fixed initial P0 has small resonant rank, that
packet compression has a physical mass gap, or that P.408 is proved.
Both Clay promotion flags remain false; TG141 OG5 unchanged.

## Verification

Local assistant container OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout
90s python scripts/check_ym_p408_packet_return.py: 1586 exact rational
assertions and 2400 floating checks PASS. Rational two-energy blocks down
to scale 10^-30, signed two-energy mark and metric, exact pencil residual,
offset reopening; dense random positive transfers, compression eigenvectors
on both sides of the packet, both unequal pad orientations and normalized
near-band error. Finite algebra/numerical tests, not continuous Wilson
integration, interval enclosures, kernel verification or independent
review. No CI or master mutation.
