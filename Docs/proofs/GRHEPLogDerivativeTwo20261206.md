# EP Lemma 16: actual logarithmic derivative at 2

Recovered pinned Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365:
NumberTheory/LSeries/Dirichlet.lean blob adc4d5b6a96f5f12332bbc5fe723c09e23b6c34f
has LSeries_twist_vonMangoldt_eq and both summability lemmas.
DirichletContinuation.lean blob e39164d48850d4eb0a503641da5448b562c45936
has LFunction_eq_LSeries and deriv_LFunction_eq_deriv_LSeries.
Basic.lean has norm_term_le. GRHEPLogDerivativeTwoExact.lean uses these
actual declarations for the LFunction logarithmic derivative on the
same Dirichlet character, conditional on the positive Mangoldt series
cap. Kernel elaboration is outstanding.

Ordinary mathematical proof of the numerical premise:
At s=2 the twisted von Mangoldt series is absolutely convergent and
|χ(n)|≤1. The absolute majorant is sum_{n≥1} Λ(n)/n². Nonnegative
prime-power regrouping yields exactly sum_p log p/(p²−1).

Compute its prime prefix for N=2^20. For rational y∈[1,2], use
z=(y−1)/(y+1)∈[0,1/3], log y=2 sum_{j≥0} z^(2j+1)/(2j+1).
After 16 terms the remainder is bounded by
2 z^33/(33(1−z²))≤z^33. Integer ceiling arithmetic on the 10^24
grid upper bounds each term, power recurrence, and quotient. For
p, reduce to log(p)=k log 2+log(p/2^k).
The prime sieve is an ordinary Eratosthenes enumeration.

For the prime tail use log p/(p²−1)≤N²/(N²−1)*log p/p²,
and majorize by all integers n>N. Since log t/t² decreases for
t≥N, the sum is bounded by the integral (log N+1)/N.
This gives a strictly valid upper bound by outward rounding.

Actual local execution timeout 90:
PASS primes=82025 scale=1000000000000000000000000
subtotal_upper=569960039633674753998666
tail_upper=14174407588207652389
total_upper=569974214041262961651055
total_upper/scale < 0.570.

Exact executed script blob 6db909a62466f1e39d396eab7a48efb598ec2f2a.
This is a mathematical interval calculation with executed arithmetic,
not a Lean certificate for sieve, series regrouping, tail integration
or the numerical premise. No new proof admission. Combined with the
prior Lemma 17 spectral estimate, only its Laurent identity and
formal numeric/spectral transports remain for the even-character cap.
