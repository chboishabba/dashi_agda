# Auxiliary period fields and integral infinity-lattice acquisition

DASHI implementation of the original OpenAI preprint, Deterministic
Polynomial Factorization over Prime Fields, 4 October 2026, Sections
3.1–3.3, 4.1–4.4 and 8.1–8.2. Source:
https://wcook04.github.io/plectis-atlas/papers/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026.html
(HTML source inspected; no PDF retrieval this turn).
Original cyclotomic construction and separation argument attributed to
that manuscript; this is not independent validation of its full theorem.
New executed reference check_grh_cyclic_cover.py.

## Direct period basis, no auxiliary cyclotomic factorization

Assume p,q,l prime, p>q, p!=l, l=1 mod 12q and p^((l-1)/q)!=1 mod l.
Let H be the q-th powers in (Z/lZ)^*, C_j its q cosets. In the actual
quotient R=F_p[T]/Phi_l(T), define B_j=sum_{a in C_j} T^a.
These form a basis of the fixed field U in Lemma 3.1:
any relation sum c_j B_j=0 has a representative of degree <=l-1
with constant coefficient zero, hence must be zero (a scalar multiple
of Phi_l with zero constant coefficient is zero). The original
geometric orbit argument gives dim U=q; thus independence suffices.
Also sum B_j=-1. Multiply two periods by cyclic convolution modulo l.
The coefficient c_a is constant on H-cosets since H acts on both
input cosets. Since T^l=1, and sum_{a=1}^{l-1}T^a=-1, the output
coordinates in this basis are c_{a_j}-c_0. This computes the actual
multiplication table without factoring Phi_l or even computing the
full nullspace. Frobenius permutes the q cosets by p, a q-cycle
by the verified auxiliary-prime condition. This also gives the field
property by geometric CRT, including characteristic dividing |H|:
the proof uses invariant orbit-constant functions, not averaging by |H|.

q=2: v=B_0-Frob(B_0) is nonzero and Frob(v)=-v. Its square is a
base scalar c, with c^((p-1)/2)=-1. Raising c to the odd part of
p-1 gives the full binary-primary generator. This pays the external
generator input of the earlier signed pair splitter conditional on
the supplied auxiliary prime. No LLS witness search in this branch.

Odd q: require a certified irreducible factor f of Phi_q, strictly
smaller degree q-1; K=F_p[X]/f, z=X mod f, d=ord_q(p)|q-1.
The code takes irreducibility as a precondition; the test harness
independently checks it. In U tensor K, Frobenius over K is a q-cycle
on period basis. The vector u=sum_{i=0}^{q-1} z^(-i) Frob_(p^d)^i(B_0)
is nonzero because its coefficients on distinct basis elements are
nonzero. Frob_(p^d)(u)=z u. Hence u has q-primary order q^(s+1),
s=v_q(p^d-1), by LTE and the exact eigenrelation. Power by the
prime-to-q part of p^(dq)-1 and then by q: obtain omega of exact
order q^s, lying in K. Scalar embedding is constant negative
coordinates because sum B_j=-1. No enumeration of the large
multiplicative subgroup. This directly specializes the original
linear-system construction to the explicit cyclic basis.
The prior partial factorer is called only on Phi_q; if no known
irreducible factor exists, hold, not an oracle. Full increasing
degree induction still needs complete OddSplit.

Cost: enumeration and period products O(l+q^2*l^2) integer
operations (loose bound); multiplication table q^3 scalars.
Tensor dimension qd<=q(q-1), all powers exponent bit length
O(qd log p), polynomial field-operation cost via schoolbook
arithmetic. This is polynomial in numerical l, q and log p,
conditional on a bounded smaller-degree factor call. The auxiliary
search is bounded by explicit cap, trial division and modular
power; no universal cap derived here. Earlier Hecke auxiliary
prime existence obligation is unchanged.

## Exact integral boundary inverse

Let Lambda={(w_0,...,w_(q-1)) in Z^q: sum w_i=0}, sigma rotate
one place, lambda=1-sigma. For lambda v=w, recurrence
v_i=v_(i-1)+w_i gives a_0=0, a_i=sum_{j=1}^i w_j,
v_i=v_0+a_i. Augmentation forces q v_0=-sum a_i.
Thus existence iff q divides sum a_i; when true there is exactly
one v in Lambda, and it is given by v_i=a_i-(sum a)/q.
The zero-sum condition verifies the cyclic i=0 equation.
This is an executable O(q) integer inverse and obstruction test.

For e=(-1,1,0,...,0), Lambda is freely generated over
Z[xi] by e, xi acting by sigma. The cyclotomic identity
q=unit*(1-xi)^(q-1) and Z[xi]/(1-xi)=F_q imply
v_lambda(Ne)=(q-1)v_q(N). Thus with r=v_q(N), m=1+(q-1)r,
W_t=lambda^(-(t-1))Ne exists uniquely for t<=m;
W_m is not divisible by lambda. Bound m<=q^r<=N by
Bernoulli. Each inverse's coefficients grow by at most 2q
times the prior sup norm, hence bit size O(log N+m log q).
Retain integer vectors (not only divisor classes).

## Forced-separation weld, exact remaining geometry

Original Proposition 4.6: after acquiring rational class d_m
with lambda^m d_m=[Ne], let d_t=lambda^(m-t)d_m.
A reached test requires lambda d_t=[W_t]. Original Lemma 4.2
says its labels express (d_t,W_t) in the first retained module T_1;
constant labels imply pair zero because sum epsilon_i=0.
Pair zero is stronger than equality in J: there exists an actual
W' in Lambda with d_t=[W'] and W_t=lambda W'. Uniqueness of the
inverse identifies W'=W_(t+1) for t<m. At t=m this contradicts
the executed integral nondivisibility condition. This is a
conditional ordinary proof of the receiver; it does not produce
the class d_m, divisors, principal functions, or labels.

Original Lemma 4.3 lifts rationality through filtration depth
m=1+(q-1)r: Frobenius-1 lowers one, q lowers q-1, binomial
expansion of (1+A)^q-1 raises lowering by q-1 per iteration;
q^r field extension suffices. This uses actual Jacobian
and T_t module geometry, not merely the computed lattice.
Need the literal cyclic-cover finite-support fractional-ideal
arithmetic, simultaneous divisor sum, promised norm equation
algorithm (local cyclic-algebra orders, rational fiber rank-one
idempotent, global-section linear systems), LambdaDivide, function
circuits and evaluation at unknown ramification points. No
completed odd splitter claimed. The field and lattice code is
independent of these outstanding obligations. No new formal
Lean/Agda proof bodies in this tranche.

Local actual timeout 90: PASS fields=28 binary=7 odd_primary=20
held=1 lattice_chains=1451 levels=9321.
Includes 61-bit prime, q=2,3,5,7, 8 lattice primes to 19,
N<=1000, bounded auxiliary search negative control.
Binary and odd order checks are within 28 fields; one smaller
factor call holds. 9321 levels are within 1451 chains, each chain
checks terminal failure. SymPy used only to verify the smaller
factor, not acquire it. Executed source blob
db8ea079f662e1e8453f53490d872c686252acee.
No Rust/Lean/Agda on local PATH; no CI, merge, general factoring
theorem admission or RSA recovery claim.
