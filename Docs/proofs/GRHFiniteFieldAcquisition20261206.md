# A–D: Frobenius fixed-space factoring and characteristic-power acquisition

DASHI reference implementation: scripts/check_grh_field_acquisition.py.
Original mathematical attribution: Berlekamp finite-field factoring;
Artin–Schreier and Albert finite-field towers; Shoup, New Algorithms for
Finding Irreducible Polynomials over Finite Fields, Math. Comp. 54 (1990),
435–447, Theorems 2.1, 3.1, 3.2, https://www.shoup.net/papers/detirred.pdf.
See also Artin–Schreier towers of finite fields (arXiv:2405.10159).
This is an ordinary mathematical derivation plus independently executed
research reference, not a kernel-checked implementation or a novelty claim
for the classical methods. Prime base characteristic is a precondition.

## C/D: full factorization over a prime field, polynomial in characteristic

For squarefree monic f of degree n over F_p, write its distinct irreducible
factors f_i, i=1..r. CRT identifies A=F_p[X]/f with the product of fields
F_(p^deg f_i). The F_p-linear Frobenius F:z -> z^p acts componentwise.
Each fixed field is exactly F_p: the p distinct prime-field elements are
all roots of X^p-X, a degree-p polynomial. Thus ker(F-I) identifies
bijectively and linearly with F_p^r. This is the actual quotient carrier,
not a guessed observer projection. Its columns are the reduced
X^(pj)-X^j for j=0..n-1. RREF produces a full basis b_1,...,b_r.

For every pair i != j, some basis b_k has different values in the two
CRT components: otherwise all their linear combinations agree, contrary
to the unit-coordinate vector in F_p^r. For each basis element and each
c in F_p, gcd(g,b_k-c) retains precisely the irreducible factors of a
current piece g whose coordinate equals c. The gcd pieces are pairwise
coprime and their product is g. Iterating basis coordinates partitions
into singleton components by the separation result. Each output is
irreducible; the final count is r. This is the algebraic acquisition
proof, rather than merely a Rabin test on candidates. It is the concrete
realization of consumer-relevant collision, separating residual, strict
refinement, and full inversion. No unknown RSA factorization is implied.

For general nonzero monic f, if f'=0 then f is the pth power of the
polynomial obtained by keeping the p-multiple exponents (coefficients
are in the prime field). Factor the latter and multiply multiplicities
by p. Otherwise if gcd(f,f')=1 use the squarefree method; else recurse
on gcd(f,f') and its exact quotient. Both have strictly smaller positive
degree, and multiplication retains every multiplicity. The implementation
returns a monic factor list with repeated copies; for an arbitrary
nonzero nonmonic input multiply by its original leading scalar separately.
Zero is deliberately outside the domain.

Conservative resource accounting with schoolbook arithmetic: at squarefree
degree n, O(n^2 log p) field operations to obtain X^p mod f, O(n^3)
to form the remaining columns and row-reduce, at most n basis vectors
times n current pieces times p base constants; a gcd and exact quotient
cost at most O(n^3) field operations by Euclidean degree descent.
Thus O(n^2 log p + p n^5) field operations/inversions, and a loose
O(p n^6 + n^3 log p) bound including the multiplicity recursion
(at most 2n-1 nodes, degree sum conserved in binary branches).
This is polynomial in n for fixed/small p, NOT generally polynomial
in log p. No claim of a tight clock or measured bit-complexity.
Python exact reference uses its own polynomial arithmetic/RREF;
SymPy appears only in the independent test oracle.

## C: characteristic-power degree p^k without candidate enumeration

Start with a=1 in F_p, absolute trace 1, defining polynomial X-1.
Inductively let f be the minimal polynomial of a generating
K=F_(p^m) with m=p^j and Tr_(K/F_p)(a)=1.
The map u -> u^p-u on K has kernel F_p, image size p^(m-1),
and trace zero by telescoping. Absolute trace is surjective:
its polynomial sum_{i=0}^{m-1} X^(p^i) is nonzero of degree
p^(m-1)<p^m (or directly use the witness a). Hence the image
is exactly the trace-zero hyperplane. X^p-X-a has no K-root.
It is irreducible: for a root alpha, all roots are alpha+c,
c in F_p. Frobenius over K permutes them by a nonzero
translation (otherwise alpha lies in K), which has order p.
Thus the Frobenius orbit has length p. The composed polynomial
g(X)=f(X^p-X) is irreducible over F_p: alpha contains a=alpha^p-alpha,
so its extension degree is mp=deg g.

In L=K(alpha), set a'=-a alpha^(p-1). The conjugates are alpha+c.
Summing (alpha+c)^(p-1) over c in F_p gives -1: the power
sums of c^i vanish for 0<=i<p-1 (including i=0 in char p),
and the last sum is -1. Therefore Tr_(L/K)(a')=a, and absolute
trace transitivity yields Tr_(L/F_p)(a')=1.
Every proper subfield of L has index divisible by p since
[L:F_p]=p^(j+1); its elements have absolute trace zero in L
(by repetition of the Frobenius orbit). Consequently a' has full
degree mp. Its powers 1,a',...,a'^(mp-1) are a basis. Solve the
single linear relation for a'^mp via Gaussian elimination on
the same quotient carrier, giving its monic irreducible polynomial.
Iterate without enumerating candidate field elements or polynomials.

With target degree D=p^k, each stage works on at most D coefficients.
Schoolbook modular multiplication costs O(D^2); trace uses at most D
Frobenius steps of O(log p) multiplications, basis computation O(D)
multiplications and O(D^3) elimination. Horner composition, coefficient
normalization and dense storage are polynomial too; a safe loose
O(D^4 log p) field-operation bound covers the entire geometric tower
(k<=D), including p<=D for k>=1. With polynomial-cost base-field
arithmetic this is polynomial in D and log p. This is an unconditional
special-family construction, not a general arbitrary-degree constructor.

## Original-source reconciliation and remaining exact weld

Shoup Theorem 3.1: for a prime ell|n different from p let
m=ord_ell(p). Factor Phi_ell, then iteratively factor f(X^ell)
until the root has full ell-primary order in F_(p^m)^*.
This constructs the ell-nonresidue needed by Theorem 2.1.
The rendered p8 establishes reduction to prime-field factoring;
Theorem 3.2 gives a bound with p^(1/2), not a general bit-polynomial
algorithm. Need actual prime-power Kummer/subfield extraction (including
ell=2 exceptional case), coprime-degree compositum/minpoly transport,
and general uniform factoring acquisition. Do not treat Evdokimov's
GRH quasipolynomial bound as a general polynomial-time theorem.

CompPoly@501422c81d6d6b53b371d9429c070a5e733dfb62 contains
Univariate/Roots/Shoup/Basic.lean edb3f8f7a61c1a9728c75aedb10ef54b2e890fdd,
FrobeniusLinear.lean d8caf5ceaef4f581b46f394f9a0bcfe404ce0f0f,
Correctness.lean b235891c1c3aa7cd44782a203bbb21bdf01f5d34.
Valerii Huhnin/CompPoly contributors, Apache-2.0, isolated Lean 4.36.
SmallPrimeTraceContext, shoupSplitLinearFactorsWith_complete and
rootProduct_satisfies_shoupSplitterInput already provide actual
trace-coordinate split for a valid linear-factor product. It is not
a complete general polynomial factoring or constructor theorem.
Reuse this donor and prior Rabin certificates. Next native proof
receivers: CRT fixed space equals product of prime fields; RREF kernel
basis correspondence; gcd coordinate fibre exactness and strict
recursion; absolute trace-one tower transport to concrete minpoly;
same-object coefficient carrier and total clock. No formal body or
kernel receipt for these new statements yet.

Executed locally, timeout 90:
PASS factorizations=772 repeated=276 trace_one_tower_layers=11.
All monic polynomials degree 1..7 over F2, 1..5 over F3, 1..3 over F5;
independent SymPy factor multisets, irreducibility and reconstruction.
Tower tests p=2 to degree 32, p=3 to 27, p=5 to 25, p=7 to 7.
Independently checked minimal polynomial degree, irreducibility and
trace-one condition. Exact executed script git blob
3ef41507627310a0dc7a03b22cfa10d98ed6c8ac. No CI.
No native Rust implementation, formal acceptance, or secret recovery claim.
