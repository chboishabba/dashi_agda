# Consumer-relative paid union, coprime plan costs, and direct weighted EP intervals

Johl Brown / DASHI integration. Classical Good–Thomas CRT FFT, finite graph
closure, finite combinatorial optimization and the original weighted prime
power argument. EP source: Anne-Maria Ernvall-Hytönen and Neea Palojärvi,
*Explicit bound for the number of primes in arithmetic progressions assuming
the generalized Riemann hypothesis*, Math. Comp. 91 (2022),
DOI 10.1090/MCOM/3691, arXiv:2003.01925v4, printed pp. 2–3, Theorem 3,
https://arxiv.org/pdf/2003.01925v4. GMP, Boost, Mathlib and existing DASHI
arithmetic attribution retained. Parent 36b33236. All results below are
finite or conditional as explicitly stated.

## 1. CRT-inclusive scalar row cost

For n=ab, gcd(a,b)=1, let e_a=b*(b^-1 mod a), e_b=a*(a^-1 mod b).
Input j=i*e_a+j_b*e_b and output k=r*e_a+t*e_b give
w^(jk)=(w^e_a)^(i*r)*(w^e_b)^(j_b*t), because the cross products vanish
modulo n. The canonical child roots are w^b and w^a; their coefficient
addresses are r*(e_a/b) mod a and t*(e_b/a) mod b. Thus a canonical child
callback suffices even when the actual CRT primitive subroot differs.
Same proof with negative phases. No extra field or convolution authority.
Scatter back to the original output address k.

The existing scalar planner now charges a*C(b)+b*C(a) for coprime
splits, and retains +n twiddle products for noncoprime splits. Its
convolution kernel cost remains pure CT because row_ct is the actual
convolution executor. At a fixed joint root order the DP compares all
proper factor splits and admitted direct/Rader/Bluestein alternatives.
The joint-root search is still bounded greedy, not global optimization.

New helper grh_fourier_coprime_row.h is called by the actual
joint_row recursion through a canonical-child callback. Callback failure
does not publish output. Native tests cover all ordered coprime proper
splits of lengths 2..240, trial-certified fixture fields and exact
root order, both signs, direct sum comparison and late child failure.
Plan oracle independently considers every proper divisor split; same
selected joint order used for previous/current full-row cost comparison.
The test's operation count is a model of multiplication/addition costs,
not a timing or a memory-movement measurement. The full revised joint
conductor/GMP/V3 integration was not compiled in this turn.

## 2. Exact finite paid-union portfolio

Let A be the downward-closed set of evaluated cells in the immutable
append-only graph. For root r let U(r)=Anc({r}) minus A, with r included.
For each ordered consumer coordinate i, the trusted compiler may offer
one or two equivalent roots R_i. The exact marginal cell objective for
a chosen tuple (r_i) is

  min_{r_i in R_i} | union_i U(r_i) |.

Each root closure is obtained by the original Paid traversal, stopping
at paid cells. The union is maintained by reference counts while visiting
all choices, with a partial-union cardinality as a monotone lower bound.
Prune a subtree only when its cardinality is already >= the best complete
tuple; it cannot contain a strictly better solution. With at most eight
coordinates and two options each, the exhaustive tree has at most 256
leaves. The selected roots preserve coordinate order. Quote and choice
do not evaluate or alter the paid table. The original read publishes
only after all staged cells pass, and then pays exactly the quoted union.

An independent cheapest-root heuristic can fail: two individual
closures of size 5 may have union size 9; two closures of size 6 sharing
a five-cell chain have union size 7. This is an explicit native test.
The cardinality objective is not total elapsed cost. Compiling multiple
routes, memory use, operation weights, external field acquisition and
semantic verification are not free. Only the trusted compiler may assert
that roots represent the same coordinate. No arbitrary external alternative
root is admitted as equivalent.

DynamicGraph::readBestModes is an opt-in bounded receiver compiling
the direct original tensor character sum and the existing selected
full-grammar plan in the same admitted field and builder. It chooses
a mixture of roots by the exact unpaid union, then uses readPaid and
checks actual new-cell count against the quote. The independent raw
DFT route uses the same mixed-radix phase-address labels. It does not
assert equality of signed carry receipts across different operation
graphs; output residues agree. Both compiled alternatives can remain
in the graph and consume resource limits, including on refusal.
Existing default readPaid/forward/project APIs remain unchanged.
The revised actual adapter and its added Fourier portfolio integration
tests are source-written only in this turn. A fresh local full build
could not be completed because raw repository network DNS is unavailable
and the earlier reconstructed source tree is no longer present.

## 3. Direct EP Theorem 3 interval count

For q>=3, gcd(a,q)=1, 2<=l<h, assume GRH for q and all its divisors
as in the actual Theorem 3. Let P be the literal public prime count,
psi the selected von Mangoldt sum, theta the selected prime-only
weighted sum, and R the proper prime-power residual, all original
finite carriers. Thus psi=theta+R. Let E3(q,x) be the published
Theorem 3 error, including its original three-branch R1(q).
The two strict endpoint estimates imply

  psi(h)-psi(l) > (h-l)/phi(q)-E3(q,l)-E3(q,h) >= W

for a rational lower bound W.

For each k>=2 with 2^k<=h, the number of possible integer bases b>=2
with l<b^k<=h is floor(h^(1/k))-floor(l^(1/k)). Proper selected prime
powers form a subset of these bases for each k; log p <= log(h)/k.
Consequently

  R(h)-R(l) <= log(h)*S(l,h),
  S(l,h)=sum_{k=2}^{floor(log_2 h)}
             (floor(h^(1/k))-floor(l^(1/k)))/k.

This counts only the actual interval, not the entire global residual
through h; ignoring primality and residue when bounding the bases is
conservative. Repeated integer powers across exponents do not cause
undercounting. Every proper prime power has its unique prime base and
exponent. Likewise theta(h)-theta(l)<=log(h)*(P(h)-P(l)).
Subtract the residual from the weighted endpoint inequality and divide
by the strictly positive log(h). Then

  P(h)-P(l) > W/log(h)-S(l,h).

Use an upper log enclosure when W>=0 and a lower log enclosure when
W<0. With resulting rational lower endpoint m, the nonnegative integer
count is at least max(0,floor(m)+1). This derives a prime acquisition
schedule directly from Theorem 3, without invoking Theorem 1,
Abel summation, li(2), Euler constant or any logarithmic integral.
It admits l<q provided l>=2. Theorem 3 itself remains conditional
and its full analytical proof-source admission is NOT completed.
Do not replace the published theorem with a heuristic or assert GRH.
For the original EP1 route retain the separate li and partial
summation obligations. Both routes remain useful independently.

The numerical receiver reuses the exact rational log, sqrt, pi and
totient bounds of grh_ep_interval.py. All coefficients and three
R1 regions are literal; q boundary comparisons are integers.
Integer-root binary search uses a strict upper power bracket and
returns the largest admissible integer. The schedule is bounded
geometric endpoint search, not a minimal cutoff theorem. Replay
recomputes the full exact rational receipt in the independently
supplied normalized residue and interval scope. It makes no positive
prime decision. This receiver supplies the same explicit query
interface as the already executed native/wide acquisition paths;
no fresh native handoff or huge interval enumeration was run here.

New GRHEPWeightedIntervalExact.lean writes the finite theta interval
upper comparison and strict weighted-to-natural count receiver using
the actual theta, residual, psi, publicCount, append_prime/rejected
and epError owners. The combinatorial local root-budget transport
and transcendental rational transport remain explicit proof
obligations. No Lean or Agda executable available; source-written
proof bodies only. Actual EP analytical estimate still a premise.

## 4. Reproducible local execution receipts

The original planner header, demand header and grh_ep_interval.py
were reconstructed from connector text and checked by git hash-object
against original blobs 55e66f84, 5e988e42 and 8785d4fa before editing.
New/modified exact locally executed blobs, committed and matched:
- grh_fourier_joint_plan.h 926eaefe / 39b290cb2d2a979788c82ed4c2b106ecc72f2c34
- grh_fourier_coprime_row.h c84a7af5 / d0dc7d69a2601d9223a6cecd62f9545054797044
- check_grh_fourier_coprime_row.c 01d107af / c87092fd593e6ddb082faeef0d423354c682f53e
- check_grh_fourier_joint_plan.c d26b38c7 / 946580063de2114665c02b256bc66b20ec9dbed7
- modular_hyperfabric_demand.hpp 09dc48c0 / 3e28f86433648ba8902a96a6c739af1df773db87
- check_hyperfabric_portfolio.cpp b3b1a400 / df62b3cb68528b4cd373347908efc04d69f376a9
- grh_ep_weighted_interval.py c7216b52 / 25d4da4a63c40fbde2b99c0acb3185afad46f8f7

In a local directory containing the exact sources, compile each C test
with gcc -std=c11 -O2 -Wall -Wextra -Werror; compile the C++ portfolio
test with g++ -std=c++20 -O2 -Wall -Wextra -Werror. Repeat each with
-O1 -g -fsanitize=undefined -fno-sanitize-recover=all; timeout90
each execution. All six native runs pass:

  PASS roots=239 coprime_splits=518 coefficients=143344 refusal_controls=1036 prior_model=2284050 new_model=2266808
  PASS ct_costs=8192 shapes=20 expanded=9 rader_nodes=58 bluestein_nodes=3 baseline=11448827 planned=2025987 refusals=4
  PASS portfolio_checks=2001 chosen_new_cells=14056 individual_greedy_cells=14581 refusals=500

Portfolio fixture: explicit overlap counterexample plus 500 graphs,
four successive bounded portfolios each, independent exhaustive oracle
over all choices and independent closure, exact paid quote, repeated
zero-cost choice, invalid root refusal. All cells in the independent
portfolio graph evaluate to zero; this isolates closure accounting
rather than proving Fourier equivalence. Counts are structural fixture
metrics, not production V3 or timing results.

EP execution:
  timeout 90 python grh_ep_weighted_interval.py
  PASS roots=108 power_intervals=44 endpoints=28 schedules=7 mutations=42 enumerated=2 domain_refusals=4

Independent exact integer-root and interval integer-power enumeration,
mpmath 80 dps endpoint comparison including both R1 cutoffs (diagnostic,
not proof premise), exact rational replay and two small interval prime
counts independently enumerated with SymPy. Same endpoint search and
target 3 as old EP1 comparison, with old four-piece lower main term.
q=3,l=3: h3=786435, h1=6291459, lower3=7345.
q=7,l=100: h3=7340132, h1=29360228, lower3=16330.
q=49,l=1000: h3=411042792, h1=1644168168, lower3=67341.
q=121,l=500: h3=4060086772, h1=8120173044, lower3=368765.
q=4097,l=4097: h3=8798240509953, h1=17596481015809, lower3=11696476.
q=49,l=2: h3=411041794, lower3=67804, EP1 domain unavailable.
Wide q=3,l=461168601842738790398: both h=461168707395855056894;
EP3 lower=463475311778. Not full count enumeration.
No universal dominance or minimal endpoint claim.

Actual source-only attachments:
grh_character_joint_exact.c 1f662340; modular_hyperfabric_dynamic.cpp
2944e9c6; GRHEPWeightedIntervalExact.lean 056dfe57. Full new
joint scalar and V3 adapter builds, kernel execution, EP analytical
source, actual weighted-to-wide handoff and all matched performance
remain pending. No CI, merge, GPU or VkFFT execution. DASHI only.
