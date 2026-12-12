# Restricted promised norm solver: actual global-section acquisition

DASHI implementation weld, 6 December 2026. Original algorithm and attribution:
OpenAI, Deterministic Polynomial Factorization over Prime Fields, 4 October
2026, Sections 6.1–6.5, Lemmas 6.2–6.5, Theorem 6.1, Proposition 7.1.
Reopened HTML source https://wcook04.github.io/plectis-atlas/papers/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026.html
(lines 675–928). This is an ordinary mathematical specialization and executed
research reference, not independent validation of the full preprint.

Inputs: odd prime q dividing N=deg F, prime p>q containing primitive zeta;
monic nonconstant squarefree coprime F,G in F_p[X], deg G=D. Supply residue
roots R^q=G mod F and S^q=F mod G, verified on the actual quotient rings.
The norm promise is an explicit mathematical premise for completeness.
No witness h is an input. The solver uses the original cyclic algebra
Y^q=F, V^q=G, VY=zeta YV. Its basis is W_ab=Y^a V^b, a,b<q.

## Smaller exact global-section ansatz
At primes of F the original local model has Y weighted shift F and V
diagonal zeta^j R; v(G)=0. At primes of G, Y is diagonal zeta^-j S and
V weighted shift G; v(G)=1. All other finite places use the standard
order. These are maximal orders with Hensel lifts of the verified
unit roots. Trace duality tr(a W_ab^-1)/q bounds possible coefficient
poles by one at F only when a>0, and one at G only when b>0.
At infinity, z=X^-1, Y=z^(-N/q) diag(zeta^-j S_inf), V weighted
shift G. Every entry of W_ab^-1 has valuation >=aN/q, since inverse
V powers have nonnegative valuation for polynomial G. Thus every
global section coefficient belongs to
 P_ab/(F^[a>0] G^[b>0]),
 deg P_ab <= deg denominator - aN/q.
This bound replaces the original coarse H^M ansatz only in this
restricted squarefree coprime polynomial family. It follows from
the same trace dual identity and does not drop actual sections.
The number of scalar unknowns is at most q^2(N+D+1).

Clear denominator H=FG. For each finite group F,G, require the
matrix numerator to vanish modulo that polynomial. As the poles
are at most simple, residue roots suffice for these constraints;
no higher finite Hensel precision is needed in this family. The
infinity expansion uses S_inf^q=z^N F(1/z), S_inf(0)=1, computed
coefficient by coefficient with invertible derivative q.
Negative powers through z^-D vanish, and the constant matrix
is retained for evaluation. D+1 terms suffice. Every constraint
is linear and no irreducible support factorization is invoked.

## Fiber acquisition and exact verification
Compute the global-section kernel and the image at infinity.
Use tr(ab) to find the radical of the image, its common column
kernel, a vector v and row w with wv=1. Lift vw by linear solve
to b. Original projective-line bundle splitting shows the image
is conjugate to a full block upper triangular algebra on promised
inputs. The first block column space is the common kernel above.
The characteristic polynomial of the global endomorphism is
constant, so b^q is a rank-one idempotent e. Solve Ve=he in the
q^2-dimensional cyclic algebra over F_p(X). The representation
is faithful and iterating V gives Norm(h)e=Ge. Nonzero e implies
the requested equality. The code independently checks e^2=e,
q times its identity coefficient equals 1, Ve=he, and multiplies
the q conjugates of the recovered h to check exact Norm(h)=G.
For the rank receipt, q<p and idempotence imply tr(e)=1 means rank 1.
SymPy rational functions are checked by zero differences because
equivalent fractions can have different denominator normalization.
No general bit-clock verified: this restricted dense linear algebra
has polynomial matrix dimensions, but actual rational elimination
degree/bit accounting, general coefficient fields and dynamic
zero-test splitting remain outstanding.

## Executed receipts
Local timeout 90, PASS norms=33. Thirty cubic examples over primes
7,13,19; two quintic examples over 31; one cubic with nonconstant
interpolated choice of residue roots. Fixture family G=F-c^q
is generated from planted norms, but the solver takes only F,G
and residue roots, not the planted rational-function witness.
All runs had image dimension q^2; a nontrivial block-upper-triangular
image is not yet demonstrated in the integrated norm solver.
Exact source blob 922f780e0b438b66ab2aa73953fac2025bc94d77.
Initial verification failed on structurally unequal equivalent
SymPy fractions; corrected to exact differences. The broader
quintic campaign was stopped and replaced by bounded selected
coverage; no claim of those uncompleted tests.
Remaining: arbitrary rational G, multiplicity layers and overlapping
ramification, local residue-root production over finite reduced
algebras, extension-field support, fraction ideal/section reduction,
norm-to-divisor principal computation, simultaneous LambdaDivide
and ramification labels. This is not an executable full odd splitter,
a formal proof, or a production Rust implementation. No CI.
