# Finite divisor arithmetic and ramification receiver

DASHI specialization of OpenAI, Deterministic Polynomial Factorization over
Prime Fields, 4 October 2026, Prop 5.1, Lemma 5.2, Prop 7.1 and Sec 8.
HTML source reopened at lines 542–601, 910–928, 998–1022.
Prime base field, q odd prime prime-to-p, monic squarefree F, primitive zeta,
valid nonzero fractional ideal and monic bound H are preconditions.

Represent I by the k-subspace H I / H²O inside O/H²O with
O=k[X,Y]/(Y^q-F). Close generating subspace under X,Y using rank
increases, at most 2q deg H. Include H² as implicit numerator generator.
Product uses pairwise generators over denominator H1 H2; sum and
intersection embed into that common bound; inverse imposes u*g=0
mod H² for every numerator generator g, which means (u/H)(g/H)
is integral. All conditions finite, linear, no support factoring.
Deck action on functions substitutes zeta^-1 Y. These are actual finite
ideal operations, not lists of known support points.

For compression, compute the image of I intersect O inside O/H O
as the kernel of orthogonal conditions on the H-multiplied vectors.
Compute multiplication by X on the quotient and its characteristic
polynomial h+. Repeat with I inverse for h-. By the original
Cayley-Hamilton argument H'=h+h- is a valid bound. Transfer every
old generator numerator to new denominator by exact division,
then rebuild the quotient subspace. The dimensions and polynomial
degrees are bounded by input bound degrees and materialized divisor
absolute degrees. This is an ordinary proof; no native bit clock.

Orbit maximum: input E with zero orbit sum; S_j=sum sigma^i E.
In finite ideal coordinates compute products for sums and intersections
for maxima, compress each stage. V=max(0,S_1,...,S_(q-1)) obeys
sigma V=V-E by cyclic shift, so lambda V=E. Verify this actual
ideal identity in an unramified orbit fixture. Infinity part and
degree-zero reduction still need the full divisor representation.

Ramified valuation: for numerator sum a_j(X)Y^j and denominator
B(X), repeatedly gcd each nonzero polynomial with F. Proper gcd
immediately gives a factor; otherwise divide by F until coprime.
Since F=Y^q and F squarefree, a_j/F^v mod F is the leading
coefficient in the Y-uniformizer, with exponent qv+j. Distinct
j give distinct exponents modulo q, hence no leading cancellation.
Subtract denominator exponent, divide unit residues in the split
algebra by powering p-2. This computes a simultaneous valuation
and leading unit without knowing the ramification roots. A
valuation distinction even in a nonminimal coefficient is a valid
earlier factor. Label receiver with supplied common valuation and
gamma checks the common qth power and tests gcd(F,u-gamma*zeta^j).
This is the terminal label receiver, not a producer of principal h
or gamma, and not a complete odd splitter.

Executed local timeout 90: PASS ideal_checks=28 (20 finite ideal and
compression checks, 2 orbit-max checks, 6 valuation/label checks).
Two cubic covers over F7,F13, ramification ideal powers, actual
nontrivial unramified point difference, constant and nonconstant
labels. Exact executed blob 6647f2651cc7db0477bd3c0c7109a3c429ee8921.
Fixture coordinates and supplied label units are used only to test
receivers. Need principal ideal constructor for general rational
functions, infinity valuations, full Riemann-Roch reduction,
simultaneous ideal norm sum, circuit principal-function producer,
and general rational norm solver (over extension fields and product
algebras). No formal kernel, production Rust, CI or odd splitter
completion claimed.
