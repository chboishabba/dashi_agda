# Which observations suffice for the glider compiler?

DASHI extension, 18 December 2026, following [GliderShtuka](GliderShtuka.md)
at [60658254](https://github.com/chboishabba/dashi_agda/commit/606582547393e1eb97809789a0e60485f1c39cb2).
The user-supplied pipeline diagram motivates the operator question.
Reuse JMD's five fractions, John Conway's FRACTRAN and Life, the original
[ordered compiler](../../scripts/check_ssp15_life_compiler_20261212.py)
and [meter](../../scripts/ssp15_life_pattern_20261212.py).
The calculations below concern this fixed program. A parameterised program
or a program that writes another program requires its own rule history.

## Consumer descent

For observation K and required answer A, group inputs by K and count
distinct answers in each group. The maximum count w is the exact minimum
size of a fixed supplementary alphabet. Fewer symbols collide by pigeonhole.
Conversely, order the distinct answers inside each group and retain their
zero-based rank. This is an existence and finite decoding argument. It
does not bound the work needed to build or access the dictionary.

The [Agda bridge](../../DASHI/ArithmeticGeometry/GliderConsumerExact.agda)
uses these existing owners.

* [Core descent](../../DASHI/Core/ConsumerDescentMinimalObserverExact.agda)
  distinguishes equality on fibres from explicit FactorsThrough. Its
  LeastSufficientConsumerObserver compares information for one answer.
  [Repair](../../DASHI/Core/ConsumerFibreRepairExact.agda) forces separation
  of every conflicting pair.
* [TOE](../../DASHI/Unified/TOECurrentMaxCutHyperfabricExact.agda) uses
  [the indexed spine](../../DASHI/Core/IndexedRelationalHyperfabricSpineExact.agda).
  Its ConsumerSufficient is an explicit interpreter. The bridge transports
  both fields between the two factor records. Fibre equality alone is not
  used to manufacture an interpreter on points outside the image.
* [PNP.Actual](../../DASHI/Mathematics/Complexity/PNPHyperfabricConsumerExact.agda)
  turns the preserved key into closure at a fixed epoch. The
  [Q1 pair](../../DASHI/Mathematics/Complexity/PNotEqualsNPQ1CoarseFineFutureSafePairExact.agda)
  motivates checking the repaired pair against each future question.
  [TypedHyperfabricCore](../../DASHI/Reasoning/TypedHyperfabricCore.agda)
  supplies a section comparing a source with the reading of that same source.
  The glider square and the 187 fibre instantiate it. The signed interpreter's
  [audit](../../DASHI/ComputerScience/HyperfabricFractranTraceExact.agda)
  owns its blocked-prefix proofs separately. No signed machine equivalence,
  Boolean circuit bound, P versus NP or physical TOE promotion follows.

## Finite experiment

Run python scripts/check_glider_consumer.py from the repository root.
All 32768 squarefree 15-register sources were evaluated. Halt leaves the
integer unchanged. Terminal means running the integer program to completion.
Gas always means the first 368-tick compiled board's neighbour visits.
The complete word excludes the halt marker. The future word starts at
the one-step output. The step count excludes halting.

| Observation | Keys | Source | First rule incl. halt | Halt flag | Terminal | Steps | Word | Future word | Gas |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| One-step integer | 27648 | 3 | 3 | 2 | 1 | 2 | 3 | 1 | 3 |
| Integer and halt | 29440 | 3 | 3 | 1 | 1 | 1 | 3 | 1 | 3 |
| Terminal | 9984 | 12 | 6 | 2 | 1 | 5 | 12 | 9 | 12 |
| Ten charges | 5888 | 18 | 6 | 2 | 3 | 7 | 16 | 10 | 18 |
| Integer and gas | 32768 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| Terminal and gas | 32768 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

Entries after Keys are alphabet sizes. A 1 means the answer already
factors. The one-step integer preserves the entire future despite losing
the past. On output 187 the sources 66, 85 and 187 cost 3264880, 1998880
and 1972640 respectively. Gas alone has 1129 values.

The earlier light-cone separation makes gas additive over rails. We sum
the original meter on 127 physically evolved blocker masks and compare
against seven complete boards. The inverse enumerates possible sources
from the terminal orders below and compares the cached cost of each.
All 32768 recoveries pass. Even floor(gas/256) suffices with terminal.
At divisor 512 only 32767 keys remain. Sources 377381116575491 and
161734764246639 terminate at 161734764246639 with costs 1531520 and
1531760. This is a compiler-specific information leak. A new layout or
meter needs a fresh check. No minimal bit claim for the raw meter follows.

## Full positive integer domain

Write a,b,c,d,f,g,h for orders at 2,3,5,7,11,13,17. Every other prime
is passive. Put m=min(a,b). In the original priority order the run has
five consecutive blocks of lengths

    m, g, a−m, d+g, c+a−m.

The first rule consumes all common 2 and 3. Converting 13 to 7 cannot
enable that rule. All remaining 2 then become 5 before any 7 becomes
3. Thus no 2 survives when 3 is restored. Finally every 5 becomes 11.
This proves termination, total steps 2a+2g+c+d−m and terminal orders

    A=v₁₁=f+c+a−m, B=v₃=b−m+d+g, H=v₁₇=h+m.

For the inverse choose 0≤m≤H, k=a−m, r=b−m with kr=0. Split A into
k+c+f and B into r+d+g. The k=0 and k>0 cases give exactly

    (H+1) [(A+1) binom(B+2,2) + (B+1) binom(A+1,2)]

predecessors of the terminal value, including itself. Consequently there
is no fixed finite source tag for unrestricted terminal recovery.
The checker compares 78125 trajectories with literal first-match steps,
enumerates 343 terminal fibres and checks 49 finite charge blocks.

For a single output y the candidate for reduced rule p/q is yq/p when
p divides y. Replay the first-match guards. Since every numerator and
denominator is squarefree, only output orders 0,1,≥2 matter. These are
all possibilities, even with unbounded passive support. The 2187 strata
have respectively 420,1057,522,180,8 instances with 0,1,2,3,4 preimages.
The four inputs for 561 are 198,1309,255 and 561. Removing halt leaves
a maximum of three. The Boolean one-trit theorem therefore has a precise
domain boundary.

## Spectrum of the diagram's deterministic sum

Use the complex Hilbert space with orthonormal basis indexed by positive
integers. Let T be the one-step map with halt fixed and U eₙ=e_{T(n)}.
This is exactly the sum of guarded shifts on disjoint first-match domains
plus identity on halt. Distinct domains can have overlapping ranges.
On each output fibre the Gram block is all ones, with sole nonzero
eigenvalue the fibre size. Hence ‖U‖=2 and U is not a partial isometry.
Appending the predecessor rank on output gives an isometry into a larger
space. It requires four labels globally or three on the Boolean domain.

In fact ‖U^j‖ grows on the order of j². Its square is the largest j-step
fibre. For a nonterminal target the five counts sum to j, so the first
four determine the fifth and the input by reversing the multipliers.
For a terminal target reached within j, use the inverse above. With k=0,
choose m,c,d,g each at most j and recover r from B. With k>0, r=0,
choose m,k,c,g each at most j and recover d from B. Thus at most
2(j+1)^4 inputs occur. Conversely set A=B=H=floor(j/5). Every predecessor
has length m+2k+c+2g+d ≤ H+2A+2B ≤ j. The displayed terminal count is
of order j⁴, proving the lower bound.

The spectrum is the entire closed unit disk. Outside it the resolvent
series converges by the polynomial bound. For 0<|λ|<1 take the chain
xᵢ=5ⁱ11^(N−i), i=0,…,N. Its bottom is fixed and each other point maps
to the preceding point. On this invariant finite span λI−U is invertible.
Solving for right side e_{x_N} forces coefficient λ^(−N) at x₁.
A bounded global inverse would have to agree with these solutions for
every N, which is impossible. Zero has a collision kernel and the
boundary follows by closedness. This operator spectrum is distinct from
the four-phase Fourier spectrum and from a semiring spectrum of monotone
homomorphisms. The latter requires an independently specified semiring
and preorder.

## A specified semiring for the invariant readout

Take finite formal sums of monomials [n] for positive integers with
natural coefficients, [m][n]=[mn], ordered coefficientwise. These are
formal basis elements, so [2] differs from [1]+[1]. For this choice
every unital homomorphism to the nonnegative reals is monotone and is
determined by nonnegative values wₚ on prime generators. Evaluation on
[n] is the product of wₚ raised to the corresponding valuations. This
follows directly from unique factorisation and distributivity.

Value preservation on every enabled step is equivalent to

    w₂=w₅=w₁₁, w₃=w₇=w₁₃, w₁₇=w₂w₃.

Necessity follows by running each denominator alone, where its own rule
wins. Sufficiency follows by multiplying the equal generator products
by the common context. Zero weights are allowed. For positive weights,
base-3 logarithms give the additive charges from the prior note.
Assigning 3 to one free generator and 1 to the remaining free generators
reads out each independent charge as a power of 3. Thus the whole family
of invariant evaluations separates exactly charge classes on monomials.
Already 6 and 33 agree on every such evaluation while terminating at 17
and 33. No postprocessing of those evaluations alone recovers the terminal
answer. This deliberately chosen preorder carries no assertion about
other tensor restriction orders or their asymptotic spectra.

## Acceptance

The Python checks passed. The Agda file is source only. The sanctioned
wrapper stopped because neither Agda nor Nix was available. The numeric
table, unrestricted proofs and operator analysis are not kernel checked.
