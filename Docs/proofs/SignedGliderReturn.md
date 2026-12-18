# Signed Conway gliders, history cost and the commutator question

DASHI research extension of [d2d391cb](https://github.com/chboishabba/dashi_agda/commit/d2d391cb0c1f5265c9a7d4eb7342bce126e6e77f), 18 December 2026.
See [executable checks](../../scripts/check_signed_glider_return.py) and
[Agda source](../../DASHI/ArithmeticGeometry/SignedGliderReturnExact.agda).

## Provenance and scope

Johl Brown identified himself as the participant in the supplied performance
discussion, image(20261218-045217).webp. Ryan Hendrix is displayed making the
exponential comparison in reply to Mr. White. Brown suggests a larger gain.
Mind in kind's question and the exchange on consciousness supply context
only. No claim about consciousness is tested. In image(20261218-045622).webp
KyleCurham asks about common endomorphism types and Hendrix affirms them.
The images do not specify a benchmark, a carrier representation or numerical
structure constants. These are screenshot credits, with no verified post URL
or priority assertion. The examples, proofs and tests below are DASHI work.

Earlier source implementations recovered from [PR 93](https://github.com/chboishabba/dashi_agda/pull/93)
and its history include the following. Dates identify Git source evidence,
independent of kernel acceptance or priority outside this repository.

* [951b0556](https://github.com/chboishabba/dashi_agda/commit/951b0556821775e344cbba7052db9a9e2fd07c07),
  19 July 2026 09:59:45 UTC (19:59:45 Brisbane), Agda local game rules.
* [c88a4af8](https://github.com/chboishabba/dashi_agda/commit/c88a4af8d55f5ac2df24f4a0ed2caaa413d059ec),
  19 July 2026 10:00:46 UTC (20:00:46 Brisbane), simulator and rule learner.

The [Agda owner](../../DASHI/Dynamics/TernaryLifeGame.agda) has classic
B3/S23 and evolving B34/S234. The [Python owner](../../scripts/ternary_life_game.py)
defaults to the latter. Its motif census explicitly excludes translated
patterns. The binary glider G and Life update come from the [SSP15 compiler](../../scripts/check_ssp15_life_compiler_20261212.py)
with [JMD and Conway attribution](../roadmaps/MonsterCRTFractranReadout20261212.md#L205-L214).
[Wolfram history fibres](../../DASHI/GameTheory/SequentialGameFractranWolframCrossPollinationExact.agda)
and [reverse cellular automata](../roadmaps/PNPSection70ESOPReverseCA20261130.md)
are distinct owners. This audit did not identify a standalone ternary
one-dimensional Wolfram rule-number implementation.

## A four-tick projection

Order the five southeast glider cells lexicographically by (x,y). Surviving
cells retain their signs. In classic mode each birth takes the majority of
three occupied parents. Thus ignoring signs commutes with the binary rule.
The independent two-plane implementation uses a live bit and a positive
bit, excluding positive on dead cells. All 3^9 neighbourhoods agreed.

Let R read the five signs after four steps in the translated frame.
From the original binary rule, each tick copies three signs and computes
two majorities. The checker derives these connections from the actual
coordinates and compares each signed step to the NumPy owner.

| Tick | Distinct sign words from all inputs |
|---:|---:|
| 0 | 32 |
| 1 | 20 |
| 2 | 12 |
| 3 | 8 |
| 4 | 4 |

Exactly the words (a,b,a,b,b) with a,b in {−1,+1} occur at tick four.
All four are fixed by R. Thus R²=R. Each uniform word has 14 preimages
and each mixed word has two. Two bits after projection suffice for all
later signed frames at known position and time. Recovering the initial
word given the projected word needs 14 tags in the worst case.

For n independent copies the number of possible source words is 32^n
and the number of projected words is 4^n. Their ratio is 8^n and the
largest recovery fibre has 14^n elements. This product assumes independent
boards or proven noninteraction. It does not apply after collisions.

For t=4q+r, apply R once if q>0, then r local phases and translate by
(q,q). The tested jump uses at most seven phase updates plus time arithmetic
and output creation. The fixed 17×17 torus has no self-collision for this
pattern. The test compares 32×76 frames including wraparound and checks a
large tick by periodicity. An exponentially large binary-encoded tick can
make sequential simulation exponentially expensive in the tick's bit length.
A binary implementation can use the same jump. No cost of producing every
intermediate frame has been avoided when those frames are requested.

Neither the default nor the hold variant of B34/S234 reproduced this seed's
translated occupancy after four steps for any of its 32 signings at the
tested origin and time. Other gliders remain possible. The current hash
tie rule takes the low bit of an XOR of odd multiples. It therefore equals
checker parity. These are not independent tie controls.

## Scaling and prior results

[SelfIndexingHyperfabricTetrationExact](../../DASHI/Biology/SelfIndexingHyperfabricTetrationExact.agda)
starts at one and forms all functions from the preceding carrier to nine
values. Hence N(k+1)=9^N(k). This is genuine tetrational growth of a
function space. An explicit arbitrary table already needs N(k) base-nine
digits. Comparing N(k+1) to a flat binary word of k bits changes the object.
[The x369/LILA integration](../roadmaps/X369E8LeechLILAPantsFullWeld20261128.md)
separates the representation from source execution.

[PNP history retention](PNPHistoryFibreRetention20261210.md) reports a
40% charged-unit saving at 96 arms against its retire baseline. The
[productive transport study](PNPProductiveConstituentTransport20261213.md)
reports 157 versus 325 productive queries at 126814 versus 245512 charged
units. These counts are cited from the repository, not rerun here.
[LILA's whole-system protocol](../LILAWholeSystemLearningEfficiencySophonticAdamWFormalMaxCut20261111.md)
requires comparable quality, time, memory and work. These records support
specific compression or coverage statements. No universal binary hardware
speedup or P versus NP result follows from the glider calculation.

## Common endomorphisms

Use column matrices A=(01), B=(12), C=(AB)^{-1} on four rational coordinates,
fixing coordinate 3. ABC=I. Each generator has entry (0,2) equal to zero.
The corresponding entry of AB−BA is one. Thus the bracket exists but
does not belong to the span of the three generators. This addresses a
logical implication, not a refutation of an unspecified representation.
The earlier [triangle](GliderIndexTriangle.md) used row-source transport.
Here the checker explicitly uses column actions.

## Checks

Run python3 scripts/check_signed_glider_return.py with NumPy and assertions
enabled. The five original Python tests passed by direct function invocation
because pytest was unavailable. The recursive Node verifier also passed.
The Agda source checks the sign equations conditional on the phase wiring.
The repository wrapper stopped before type checking because Agda and Nix
were absent. No kernel acceptance is claimed.
