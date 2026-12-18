# Full prime-field construction reduction — Shoup prime powers and coprime compositum

Source attribution: Victor Shoup, New Algorithms for Finding Irreducible
Polynomials over Finite Fields, Math. Comp. 54 (1990), 435–447,
Theorem 2.1, Lemmas 2.2–2.4, Theorems 3.1–3.2.
https://www.shoup.net/papers/detirred.pdf (rendered pp5–8).
Classical mathematical machinery, not a claim of independent novelty.
DASHI implementation weld: scripts/check_grh_shoup_constructor.py,
using the preceding actual Berlekamp and trace-one reference.
Prime p and positive target degree n are preconditions. This is an
ordinary proof of the algorithm, not a formal kernel receipt.

For prime-power d=l^e with l=p, use the previous trace-one tower.
For l!=p, select an irreducible factor f of Phi_l. Its roots have
order l and degree m=ord_l(p). Let k=v_l(p^m-1). For j<k a root
of order l^j is an lth power in F_(p^m), and all its lth roots
have order l^(j+1); they are in that same field. Factoring f(X^l)
therefore gives new irreducible factors of degree m, since any such
root has an lth power generating the previous field. Iterate to k.
A root a of the final factor is an l-nonresidue by its full primary
order. Each factoring call is on a polynomial of degree at most
m*l, with k<=m log_2 p, and m<=l-1 for odd l.

The exception l=2, p=3 mod 4 begins with X^2+1 and a primitive
fourth root (m=2,j=2). The same lifting proof applies in F_(p^2).
Here -1 is a square in the extension. For p=1 mod 4 the ordinary
m=1 branch also has -1 square. By Shoup's Lemma 2.2, the binomial
X^d-a is irreducible over K=F_(p^m) when l is odd (nonresidue
condition), and for l=2 the additional fourth-power obstruction is
excluded since -4 times a fourth power would be a square.
In the exceptional branch use exponent 2^(e-1) instead of d:
f(X^(2^(e-1))) is already irreducible over F_p of degree d,
by the tower law since the new root contains a. Exponent 1 is
the trivial linear extension over K. No field search.

For the other branches g=f(X^d) is irreducible over F_p of
degree md because beta^d=a and [K(beta):K]=d.
For m=1 g is already the answer. Otherwise l is odd and
gcd(m,d)=1. H=F_(p^d) is the unique degree-d subfield in E=F_(p^(md)).
Let z=Tr_(E/H)(beta)=sum_{i=0}^{m-1} beta^(p^(di)).
It lies in H. If its degree were a proper divisor of d, z would lie
in F_(p^(d/l)), hence in K(beta^l). Write p^(di)=l*u_i+v_i with
1<=v_i<l. The residues v_i are pairwise distinct: p^d has order
m mod l because gcd(d,m)=1. Thus z=sum (beta^l)^u_i beta^v_i
would give a nonzero polynomial relation of degree <l for beta
over K(beta^l), contradicting the degree l. This is Shoup's exact
subfield extraction, not a probabilistic choice of primitive element.
The implementation also checks both full and proper Frobenius periods.
It computes the minimal polynomial by a rectangular linear relation
among 1,z,...,z^d in the same quotient coordinates.

For arbitrary n, trial-factor its degree (at most O(n) integer
divisions, polynomial in n, which is part of the output size).
Construct each prime-power field separately. For irreducible
f,g of coprime degrees a,b, F_p[X,Y]/(f(X),g(Y)) is a field of
degree ab: the finite-field compositum has degree lcm(a,b)=ab,
so the natural surjection from the tensor product of dimension ab
is injective. Every maximal proper subfield has degree ab/r for a
prime r dividing ab; it contains exactly one of the two generating
subfields. Hence it cannot contain x+y, or it would contain both.
Therefore x+y generates the full field (Shoup Lemma 2.4).
The reference computes the powers of x+y using the two literal
monic quotient relations and solves their unique minimal relation.
No assumption of generic basis changes preserving multiplication.

Cost: all factoring calls have degree <=max(2l,l(l-1))<=2n^2,
with O(n log p) calls per prime power; the prior Berlekamp clock
is polynomial in p, n and log p. Quotient dimension md<=2n^2,
powers use exponents with O(n log p) bits, Gaussian elimination
and tensor multiplication have polynomial cost. Thus all remaining
work is polynomial in n and log p, conditional on the cost of
the prime-field factoring primitive. With our Berlekamp producer
it is deterministic polynomial time for fixed/small p, but not
uniform polynomial in log p. The general large-p gap is still
the factoring oracle (or a different genuinely bit-polynomial
construction). No inference from GRH to a general polynomial-time
factoring algorithm. This implements the Shoup reduction with
a classical small-characteristic factorer rather than claiming his
fast asymptotic implementation.

Local actual timeout 90 Python:
PASS constructions=144 mixed_degree=48 exceptional_two_lane=36.
All eight primes 2,3,5,7,11,13,17,19 and degrees 1..18.
SymPy independently checks degree, monicity and irreducibility.
Mixed and exceptional counts are subsets (may overlap).
Exact executed source blob 1db11fa6435ff45707e2a643bc54c2cffcdca467.
Previous acquisition source blob 3ef41507627310a0dc7a03b22cfa10d98ed6c8ac.
No Lean/Agda kernel check, native Rust port, timing theorem, or
large-characteristic acquisition closure claimed.
