# Glider transport and the exact SSP15 inverse cost

18 December 2026. DASHI extension motivated by the supplied Shtuka glider diagrams.
Base [95ecd8fc](https://github.com/chboishabba/dashi_agda/tree/95ecd8fc5e3353bea8d078a952459b386934a0a5).
Reuse JMD's ordered fixture and the existing Conway Life and FRACTRAN
[compiler](../../scripts/check_ssp15_life_compiler_20261212.py),
[board](../../scripts/ssp15_life_pattern_20261212.py) and
[provenance](../roadmaps/MonsterCRTFractranReadout20261212.md#L205-L214).
For the global shtuka convention see Hartl and Xu,
[§2.4](https://ivv5hpp.uni-muenster.de/u/uhartl/Publikat/HX_Unif.pdf#page=18).
The following encoding, conservation and inverse calculations are DASHI work.
[Portfolio85](Portfolio85ShtukaTOECrosswalk20261215.md) concerns a separate
absolute arithmetic comparison. Its missing geometric realization remains open.

## A concrete rank-one construction

Take the trivial line on the projective line over F₂ with base Spec F₁₆.
Write σ for coefficient squaring, fixing t, and h=t(t+1). Multiplication
by h gives an isomorphism from the Frobenius pullback to the line off
0, 1 and infinity, with divisor [0]+[1]−2[∞]. Use the inverse for the
opposite arrow convention. Its action on rational sections is D(f)=h σ(f).
The bundle is fixed. It is the section that moves.

Let G be the compiler's southeast glider, T the B3/S23 step and Gᵣ=TʳG
for 0≤r<4. Direct neighbour counts give T⁴G=τ(1,1)G. The four shapes
after subtracting the bounding-box minima are distinct. Since neighbour
counts commute with translations, each translated phase has unique signed
coordinates (x,y,r) relative to Gᵣ, even when its bounding box has moved.

Put z⁴=z+1 in F₁₆. The polynomial has no binary root and is not divisible
by the only irreducible quadratic t²+t+1. The successive squares of z
have bit codes 2,4,3,5,2. Define

    Φ(τ(x,y)Gᵣ) = σʳ(z) t^(4x+r) (t+1)^(4y+r).

The orders at 0 and 1 recover r by a common residue modulo four and then
recover x and y by subtraction and division. The coefficient checks the
phase independently. Thus Φ is injective. For r<3 both orders increment
by one. At r=3 the increment advances both anchors and restores z. Hence

    D Φ = Φ T,     D⁴ Φ = h⁴ Φ.

In particular D preserves the encoded orbit bijectively. Modulo all
translations the phase has exact period four. Before taking that quotient
the orbit is infinite. The four-state quotient has eigenobservables
i^(jr), j=0,1,2,3, with eigenvalues i^j under pullback by T.
This is a finite Fourier calculation, with no assumed ATG spectrum.

## Attach the actual guarded arithmetic

Extend the base to F_(2^60) to split all places below. Keep the same
coefficient Frobenius and curve over F₂. Assign the 15 SSP15 primes in
compiler order to distinct monic irreducibles Qᵢ of degrees 2 through 6
in ascending binary coefficient order. These degrees divide 60.
The checker generates them by trial division. Write M(e)=∏Qᵢ^eᵢ and
multiply Φ by M(e). Register factors have zero order at 0 and 1.
Unique factorisation over F₂ recovers every eᵢ independently of the clock.

For each reduced instruction a/b let A,B represent its numerator and
denominator under M. The guard is B dividing M(e). Use the first true
guard and replace h by hA/B for one tick. Each such multiplier is a
rank-one modification off the union of the indicated places and infinity.
The guard keeps the output exponents nonnegative. In a 368-tick board
use h for 367 ticks and the selected multiplier on the last tick. On
no guard, emit halt and use h on the last tick, retaining e. Thus the
final section is h^368 Φ(G) M(e') for a board started at G. The clock
represents a free signal. The physical computation supplies its rule
through the designated output rails. Blocked signals can leave debris.

This is a guarded family of maps. A single invertible semilinear map on
unmarked sections cannot implement the many-to-one output below. The
family does not encode every intermediate cell of the collision board.
The register action extends to arbitrary nonnegative exponents on these
primes. The Boolean board does not, since 10 maps to 25.

For (17/6,7/13,5/2,3/7,11/5), a linear weight annihilates every
instruction difference exactly when

    w₂=w₅=w₁₁,   w₃=w₇=w₁₃,   w₁₇=w₂+w₃.

These five equations follow by testing each rule on its denominator,
where it wins, and suffice by additivity. The other eight weights are
free. This gives ten independent charges. Ordinary log₂ changes by
log₂(a/b) on an executed instruction.

## Sharp inverse bound

For the Boolean 15-register domain, count output integers alone, forgetting
both rule and halt flag. The checker independently enumerates predecessors
by multiplying by B/A, rejecting inexact division, repeated factors and
failed priority on replay. Include the identity candidate only for halt.
This is complete because each fixed branch is injective.

| Preimages | Outputs |
|---:|---:|
| 1 | 23808 |
| 2 | 2560 |
| 3 | 1280 |

66 takes 17/6, 85 takes 11/5 and 187 halts. All yield 187. Thus a single
bit fails in the worst case. A trit indexing the sorted-by-rule valid
predecessors suffices. The checker decodes all 32768 inputs from output
and trit. This is a fixed-alphabet one-step result. Retaining the original
rule already gives an inverse. No claim of reversible Life follows.

## Reproduction and acceptance

Run from the repository root with assertions enabled.

    python scripts/check_ssp15_life_compiler_20261212.py
    python scripts/ssp15_life_pattern_20261212.py
    python scripts/check_glider_shtuka.py
    DASHI_NO_TMUX=1 scripts/run_agda29_parallel_check.sh DASHI/ArithmeticGeometry/GliderShtukaExact.agda

The original six and seven full-board suites passed, including the latter's
seven one-short gas refusals. The new exhaustive check factors through
127 physical blocker patterns. Rail pitch 836 exceeds twice the 368-tick
propagation radius plus the maximum initial span. Therefore adjacent
tiles cannot interact. This allows lookup by literal truth mask for all
32768 inputs. Counts in order were 8192, 12288, 4096, 4096, 2048 and
2048 halts. These are factored comparisons, not 32768 full-board runs.

The Agda source covers first-true partition, padded Life steps, natural
anchor coordinates and the abstract and instantiated transport laws.
Each input phase lies in [1,4]², so no birth is possible outside [0,5]²
on its next tick. Signed anchors, field geometry and the inverse bound
are justified above separately. The sanctioned wrapper stopped before
elaboration because Agda and Nix were absent. Kernel acceptance pending.
