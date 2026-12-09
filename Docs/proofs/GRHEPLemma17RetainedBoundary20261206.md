# EP Lemma 17 — finite-to-infinite retained boundary proof

Source: Ernvall-Hytönen and Palojärvi, arXiv:2003.01925v4, printed pp15–16,
DOI 10.1090/MCOM/3691. The rendered proof of Lemma 17 itself uses the correct
BMOR Corollary 1.2 error 0.247 log(qt)+6.894 (unlike its Theorem 15 statement).
This proof retains that bound; no additional normalization offset is needed.

Fix a primitive nonprincipal character, q>1, and assume GRH and the actual
BMOR count proposition. Count zeros with their analytic multiplicities on
the closed symmetric carrier. Let a=5/7, U≥8, c=.247, d=6.894,
K=log(q/(2π)), E(t)=t/π(log t+K−1)+c log(qt)+d.

Under Re ρ=1/2, |ρ|≥1/2 and |2−ρ|≥3/2. Also each norm is ≥|Im ρ|.
Thus |2/(ρ(2−ρ))|≤8/3 centrally and ≤2/|Im ρ|² outside.
For every height y≤U, the clipped inverse identity is
2/max(a,y)² = 2/U² + ∫_a^U 4·1_{y≤t}/t³ dt.
Summing with multiplicities on the literal closed carrier (finite):
sum norm ≤ (8/3−2/a²)N(a)+2N(U)/U²+∫_a^U 4N(t)/t³ dt.
The coefficient 8/3−98/25=−94/75 is negative. Drop only this term,
using N(a)≥0, and compare the positive remaining terms with E(t).

Exact primitive:
G(t)=−4(log t+K)/(πt)−[2c(log q+log t)+c+2d]/t².
G'(t)=4E(t)/t³.
The combined upper endpoint equals
2E(U)/U²+G(U)=−2(log U+K+1)/(πU)−c/U²≤0 for U≥8
(use qU/(2π)>1). Thus every closed finite norm sum ≤−G(a).
Every arbitrary finite subset is contained in one such window, and each
summand norm is nonnegative. The existing full_spectral_norm_of_finite_budget
receiver then applies: the norm series is summable, its total ≤−G(a),
and the complex series has norm ≤−G(a). No unjustified conditional
rearrangement or independent central bound.

Expansion:
−G(a)=A log q+B,
A=4/(πa)+2c/a²,
B=4 log(a/(2π))/(πa)+(2c log a+c+2d)/a².
Exact rational interval certificates give A<2.751, B<23.308,
B+.570<23.878. Since q>1, the strict EP zero sum bound follows.
The remaining analytic identification is EP eq (16): the Laurent constant
b(χ) equals L'/L(2,χ) minus this actual sum for even primitive χ.
If that identity and Lemma 16's |L'/L(2,χ)|<.570 are admitted, the desired
|b(χ)|<2.751 log q+23.878 follows. This is a conditional ordinary
mathematical proof, not a Lean elaboration or admission of BMOR.

Local timeout 90 check_grh_lemma17.py: PASS four exact scalar inequalities
and two symbolic identities. Uses existing outward-rounded rational interval
owner (blob 183a22b7f9b56fcb535e1d58f4cb7cf523222832); script blob
36ed16d1ed99dd8ba5b176914ce4bf4ef6bf2310. No floating-point acceptance.
