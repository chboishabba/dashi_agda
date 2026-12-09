# Large-characteristic signed acquisition and exact remaining odd obstruction

DASHI implementation weld, 6 December 2026. Original source:
OpenAI, Deterministic Polynomial Factorization over Prime Fields,
4 October 2026, Proposition 2.3, Lemma 9.1, Theorem 1.2 and Proposition 11.3.
Rendered public copy inspected (printed pp9,38,47):
https://mathcommunity.github.io/oai-math-revised/papers/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/Deterministic-Polynomial-Factorization-over-Prime-Fields.pdf
The even-degree splitting result is attributed there to Rónyai.
Review notes https://mathcommunity.github.io/oai-math-revised/papers/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/
(updated 5 December 2026) distinguish the unreviewed uniform algorithm
claim and the imported Hecke zero-free claim. The separate Hexagon
preprint https://hexagonmath.org/2611.00135v3 builds on these inputs;
it is not independent validation. Direct fetch of original TeX via the
GitHub connector returned 404; PDF retrieved and relevant pages rendered.
No theorem admission for the new general claim.

## Same-object Berlekamp separator

Use existing fixed-space computation, B=ker(Frob-I) in F_p[X]/f,
of dimension r for squarefree f. Under the exact CRT correspondence,
B=F_p^r. For any basis b_j let b(t)=sum_{j<r}t^j b_j.
Each pairwise component difference is a nonzero polynomial of degree
at most r-1: if zero identically, the two projections agree on the
entire basis, contradicting the coordinate idempotent. At most
choose(r,2)(r-1)<r^3 parameters are bad. If p>r^3, the r^3+1
integers 0..r^3 are distinct field elements. Test whether
1,b,...,b^(r-1) have rank r in the original quotient. This holds
iff all r component values are distinct by the Vandermonde determinant.
The previous rectangular minpoly receiver computes h of degree r;
squarefree and fully split, its roots are the unknown component values.
A proper factor S of h gives gcd(f,S(b)), a proper factor of f.
All these operations are polynomial in degree and log p. If p<=r^3,
the existing polynomial-in-p Berlekamp algorithm is already polynomial
in degree and log p at that branch. Thus no separate large-p enumeration.

## Signed binary primary-log residual without component enumeration

For monic squarefree fully split h of degree N>=2, p odd, p>N,
let A=F_p[X]/h, R=A tensor A, delta=X tensor 1-1 tensor X,
p-1=2^s t, t odd. Supplied u has order 2^s, e=delta^(p-1)
is the off-diagonal idempotent, h_0=delta^t. On each off-diagonal
coordinate h_0=u^j, 0<=j<2^s. On the diagonal h_0=e=0.
Inductively h_k=u^(j-(j mod 2^k)) off-diagonal. Define
d_k=(e-h_k^(2^(s-1-k)))/2 and
h_(k+1)=h_k*(e+(u^(-2^k)-1)d_k).
The first equation reads the kth binary digit on every component
simultaneously; the second removes it. Both remain zero on diagonal.
The exponent of h_s is zero, hence h_s=e. This is a direct
componentwise proof in the faithful tensor product CRT chart.
No discrete-log enumeration or unknown roots supplied to the code.
Let E=e-d_(s-1). Swapping the tensor coordinates sends delta to -delta;
because t is odd, it adds 2^(s-1) to the primary logarithm modulo
2^s, toggling its high digit. Therefore E+transpose(E)=e.
The row trace T=(id tensor Tr)(E), evaluated at a root, is its
tournament outdegree in 0..N-1. Newton sums compute the trace
on the polynomial power basis from h, without knowing roots.
The total is N(N-1)/2. If N even, equal integral row scores
would give the noninteger (N-1)/2. Since p>N, distinct scores
remain distinct residues, so gcd(h,T-j) is proper nontrivial
for some j in 0..N-1. For N odd the invariant allows regular
tournaments; roots {0,1,3} mod 7 give a concrete hold. Do not
claim uniform separation on odd families from antisymmetry.

Cost: tensor dimension N^2; naive bivariate products and reductions
O(N^4) field operations, O(log p + s^2) tensor products,
O(N) polynomial gcds, Newton sums O(N^2). Scalar inverse/power
cost is polynomial in log p. Supplied u can be derived from a
quadratic nonresidue by powering; conditional bounded nonresidue
acquisition remains the earlier LLS/Bach witness route. Test
harness finds verified small nonresidues in its selected primes;
not a universal acquisition proof. Monic normalization excludes
the original leading coefficient, which a full caller retains.
Recursive driver preserves multiplicities and returns (irreducible
known list, unresolved list), product equals monic input. Every
successful split lowers degree. A held squarefree piece has more
than one irreducible factor; no claim it is prime or factored.
At most O(degree) recursion nodes; all steps, including small-p
fallback, polynomial in degree and log p conditional on supplied
generator. This is a polynomial-time PARTIAL factorer, complete
on instances whose recursive split nodes succeed.

## Whole large-characteristic programme: exact source obligations

The October preprint's Theorem 1.2 has numerical auxiliary-prime
parameter E=max ell_q. In its large-p branch p>B^200000,
B=20+(n+1)(ceil(log2 p)+1), it needs for each prime q<=n
ell_q outside {2,3,p,q}, ell_q=1 mod 12q and
p^((ell_q-1)/q)!=1 mod ell_q. A small prime progression result
alone does not force this last Kummer non-splitting condition.
The claimed analytic route studies K=Q(mu_(12q)) and
M=K(p^(1/q)), a cyclic extension of degree q (Eisenstein at p).
It subtracts smoothed Dedekind prime-ideal sums Psi_K-q^-1 Psi_M:
completely split degree-one primes cancel, leaving a positive main
term if a uniform zero-free strip is supplied and errors controlled.
Degrees <=12q^2 and log discriminants polynomial in B;
the required analytic input is Hecke GRH (or a proved fixed-width
zero-free strip), not just Dirichlet GRH for Q. Need actual
Dedekind smoothed explicit formula, uniform count and non-splitting
transport; the current rational prime-character bound is not sufficient.
The preprint claims ell_q<=c B^20000000 under its strip input.
This source is a candidate route, not a verified resource theorem.

Odd splitter controlling payments: actual auxiliary-degree q field
and primary generators without recursive circular factoring; effective
cyclic-cover divisor representation retaining infinity data; division
by 1-sigma via actual promised norm equations and finite linear
systems; proof that labels force separation of ramification points;
uniform bit sizes and recursive driver. Need verify original Sections
3–8 and 10, with every dependency costed; no completed code or
formal proof for these pieces. This is the decisive D acquisition
gap, not the Berlekamp basis or inverse. Existing CompPoly Rabin and
Shoup receivers and DASHI consumer/refinement owners remain reusable.

Executed local timeout 90: PASS signed_pair_cases=150 odd_holds=13
mixed_separators=4 regular_control=1 driver=150 complete=135.
13 direct odd holds subset of 150 signed pair cases; 135 complete
subset of 150 driver cases; 15 driver holds legitimately retained.
Six primes incl. 65537 and 2^61-1, degree 2..6, repeated multiplicity
driver tests, independent SymPy irreducibility/reconstruction oracle.
Mixed separator tests use oracle factoring ONLY to check the reduction.
Exact locally executed script blob 97fb88a5ac12112bf23f4ac9f25e1c0b6af1c532.
Existing acquisition and constructor blobs verified locally:
3ef41507627310a0dc7a03b22cfa10d98ed6c8ac,
1db11fa6435ff45707e2a643bc54c2cffcdca467.
Ordinary derivations, not new Lean/Agda formal proofs; no kernel,
production Rust, CI or general RSA recovery claim.
