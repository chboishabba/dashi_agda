# Astrological cyclic observers over the DASHI wave / hyperfabric geometry

## Status and claim boundary

This note integrates a historically recognisable astrological semantic layer with
existing DASHI discrete-to-wave, cyclic-phase, observer and retained-fibre
machinery. It deliberately separates three things:

1. **astronomical geometry**: coordinate states, orbital phase and observer maps;
2. **repo-native finite mathematics**: cyclic quotients, harmonic channels,
   wave encodings, observer refinement and retained fibres;
3. **astrological semantics**: attributed interpretive conventions.

Only (1) and (2) are mathematical/physical claims. The semantic assignments in
(3) are preserved as historical or contemporary astrological conventions; this
document does not claim that they exert a force, transfer energy, predict human
outcomes, or have established empirical efficacy.

Repository authority for this separation is
\`Docs/SourceAttributionPolicy.md\`.

## Existing DASHI owners reused

This lane does **not** create a second wave or Fourier formalism.

- \`Docs/WaveAlgorithmFormalism.md\` and
  \`DASHI/Physics/WaveAlgorithmLift.agda\` already give the theorem-thin
  discrete \`-/0/+\` -> finite wave lift.
- \`DASHI/Foundations/Base369CirclePhase.agda\`,
  \`DASHI/Geometry/GielisBase369NyquistPhase36Exact.agda\`, and
  \`DASHI/Geometry/GielisNineModeFourierExact.agda\` already own the relevant
  finite circle/phase and exact selected Fourier surfaces.
- \`DASHI/Reasoning/FibreRoutingJoinedObserverAdequacyExact.agda\` owns the
  rule that different consumer-relevant coordinates remain retained fibres
  unless a proven factorisation permits projection.
- Existing signed-circle controls explicitly warn that equal size, shared
  divisors or visually similar wheels do not identify coupling graphs or
  dynamical carriers.

The new formal owner is
\`DASHI/Geometry/AstrologicalCyclicObserverExact.agda\`.

## 1. The object: one event, multiple observers, retained semantics

Let the underlying event state be \(X(t)\). A concrete ephemeris implementation
may carry positions and velocities, but the finite theorem surface only requires
that the observer maps be explicit:

\[
X(t)
 \xrightarrow{\Pi}
\bigl(
 \pi_{\rm geo}X,
 \pi_{\rm helio}X,
 \pi_{\rm local}X,
 \pi_{\rm syn}X
\bigr).
\]

These are **different observations of the same event**, not interchangeable
coordinate systems. A geocentric longitude can discard information retained by
a heliocentric state; Local Space adds observer-location dependence; a synodic
phase is a pairwise relative coordinate.

The hyperfabric rule is therefore:

\[
\text{event fibre}
\longmapsto
\text{joined observer fibre}
\longmapsto
\text{consumer-specific projection},
\]

with no deletion merely because one observer currently ignores a coordinate.

This matches the repository's existing joined-observer adequacy theorem much
more closely than treating one horoscope wheel as primitive reality.

## 2. Exact degree hierarchy

A zodiacal absolute degree is represented as

\[
\mathrm{AbsoluteDegree360}
  = \mathrm{Sign}_{12}\times\mathrm{Degree}_{30}.
\]

This gives an exact 360-position **index carrier** without importing any Sabian
wording.

The Stojanović-style local-degree observer is

\[
\rho(d)=
\begin{cases}
\text{liminal/special}, & d=0,\\
1+((d-1)\bmod 12), & 1\le d\le29.
\end{cases}
\]

Hence

\[
1,13,25\mapsto\text{Aries},\quad
2,14,26\mapsto\text{Taurus},\quad\ldots,\quad
11,23\mapsto\text{Aquarius}.
\]

The formal module makes this a literal 30-state finite map rather than relying
on prose.

### Semantic vocabulary

For the canonical/recoverable degree-theory layer we retain the common
sign-associated themes rather than social-media-only labels:

| residue degrees | sign channel | conservative semantic field |
|---|---|---|
| 1,13,25 | Aries | beginning, initiative, assertion, competition |
| 2,14,26 | Taurus | value, possessions, abundance, stability |
| 3,15,27 | Gemini | communication, curiosity, learning |
| 4,16,28 | Cancer | home, care, family, protection |
| 5,17,29 | Leo | creativity, visibility, expression |
| 6,18 | Virgo | analysis, work, health |
| 7,19 | Libra | relationship, balance, connection |
| 8,20 | Scorpio | potency, resources, transformation |
| 9,21 | Sagittarius | travel, philosophy, distance |
| 10,22 | Capricorn | work, building, long-term goals |
| 11,23 | Aquarius | ingenuity, individuality, unconventionality |
| 12,24 | Pisces | mysticism, imagination, dissolution |

Modern glosses such as "time traveller", "weird genius", "matriarch" or
"silent power" may be retained as **source-labelled modern gloss fibres**, but
must not overwrite the canonical degree-theory channel.

## 3. Critical degrees are modality-indexed

The older critical-degree convention is not a function of local degree alone.
The exact channel is

\[
C(\text{modality},d).
\]

The traditional sets recorded by Skyscript from the horary tradition are:

\[
C_{\rm cardinal}=\{0,13,26\},\qquad
C_{\rm fixed}=\{9,21\},\qquad
C_{\rm mutable}=\{4,17\}.
\]

A common modern expansion uses fixed \(8\!-\!9\) and \(21\!-\!22\). We keep
that as a **separate modern variant**, rather than silently changing the older
carrier.

This distinction matters: saying merely "22 degrees is critical" erases the
sign modality and conflates two traditions.

## 4. Sabian symbols remain a separate 360-position fibre

Marc Edmund Jones and Elsie Wheeler produced the 360 Sabian degree images in
1925; Jones later published them in *The Sabian Symbols in Astrology* (1953).
Dane Rudhyar later supplied a distinct interpretive treatment.

DASHI retains only

\[
(\text{sign},\text{local degree})\in 12\times30
\]

as the exact index. Symbol wording is not copied into the formal module.
This both preserves provenance and avoids pretending the Sabian field is the
same object as Stojanović's 12-cycle.

## 5. Astronomical observer layer

A future ephemeris adapter should instantiate the abstract event state with an
explicit reference frame and epoch. Then:

\[
\pi_{\rm geo}(X),\qquad
\pi_{\rm helio}(X),\qquad
\pi_{\rm local}(X),\qquad
\pi_{\rm syn}(X)
\]

remain separate retained observers.

For bodies \(i,j\), the ordinary relative orbital phase is

\[
\phi_{ij}(t)=\lambda_i(t)-\lambda_j(t)\pmod{2\pi},
\]

and under mean angular velocities its synodic period is

\[
T_{ij}=
\left|\frac1{T_i}-\frac1{T_j}\right|^{-1}.
\]

These equations are astronomy/orbital arithmetic. An astrological meaning
attached to a conjunction, opposition or other phase relation belongs to a
source-labelled semantic fibre downstream.

Michael Erlewine's Local Space tradition is useful here because its construction
is explicitly observer-relative: planetary positions are represented as local
directions/azimuthal lines. That belongs naturally in the joined-observer
surface rather than as an alternative ontology.

## 6. Harmonics and existing DASHI wave formalism

For a circle phase \(\theta\), the usual \(k\)-fold harmonic is

\[
z_k=e^{ik\theta}.
\]

The equal-angle aspect controls include

\[
C_2:180^\circ,\quad
C_3:120^\circ,\quad
C_4:90^\circ,\quad
C_5:72^\circ,\quad
C_6:60^\circ.
\]

This is the permitted bridge into DASHI's finite phase/Fourier machinery:
**an explicit harmonic observer**.

It is *not* permission to identify all of

\[
\mathbb Z/360,\quad
\mathrm{Degree}_{30},\quad
\mathrm{Phase}_{36},\quad
Q_9,\quad C_3,\quad C_6,\quad C_9.
\]

Shared factors \(3,6,9\) make explicit quotient or Fourier maps available; they
do not prove same-object identity. This negative control is important because
the repository already contains examples of equally sized finite sets with
non-isospectral coupling graphs.

## 7. Discrete-to-wave interpretation

The existing wave formalism gives

\[
-\mapsto(-1,0),\qquad
0\mapsto(0,0),\qquad
+\mapsto(1,0),
\]

with exact finite phase opposition and explicit cancellation obligations.

Therefore an astrological semantic field can, when a declared consumer needs
it, be converted to a finite signed observable **only through an explicit
encoding**:

\[
S_{\rm tradition}(X)
  \xrightarrow{\text{declared sign/support encoder}}
\{- ,0,+\}
  \xrightarrow{\text{existing owner}}
\mathrm{DiscreteWave}.
\]

No semantic vocabulary is itself a wave, and no astrological opposition is
automatically destructive interference. The existing
\`InterferencePruningBridge\` still requires a cancellation witness.

## 8. Provenance registry

External calibration used by this lane:

- **Nikola Stojanović degree theory** — contemporary recoverable description:
  Astrology.com, "Degree Theory in Astrology: Meaning and Critical Degrees",
  https://www.astrology.com/article/degree-theory-astrology/ ; and the
  Stojanović-attributed compilation at
  https://plutonicdesire.net/degree-theory/ .
- **Traditional critical degrees** — Skyscript Glossary, "Critical Degrees",
  including the Ivy Goldstein-Jacobson horary attribution:
  https://direct.skyscript.co.uk/glossary/critical-degrees/ .
- **Sabian symbols** — Sabian Assembly history, Marc Edmund Jones + Elsie
  Wheeler, 1925:
  https://www.sabian.org/sabian_symbols.php ; corroborating Astrodienst
  overview: https://www.astro.com/astrowiki/en/Sabian_Symbols .
- **Local Space** — Michael Erlewine, "Local Space: Relocation With Astrology":
  https://startypes.com/pdf/articles/Astrology/LOCAL%20SPACE%20-%20RELOCATION%20WITH%20ASTROLOGY.pdf .

These sources establish the **astrological conventions and their provenance**.
They do not establish physical causation or predictive validity.

## 9. Verification

\`scripts/check_astrological_cyclic_observer_exact.py\` checks:

- the exact 30->12 repeating degree map;
- the exact \(12\times30=360\) index carrier;
- modality-indexed traditional critical-degree sets;
- \(C_2,C_3,C_4,C_5,C_6\) equal-angle controls;
- a negative control preventing divisibility from promoting carrier identity.

The Agda module is intentionally theorem-thin: its finite equalities reduce by
\`refl\`. Kernel acceptance remains a separate receipt until run in the
repository's pinned local Agda environment.

## 10. Next payable bridges

1. Instantiate \`OrbitalObserverFamily\` from a pinned astronomical ephemeris
   with reference-frame and epoch metadata.
2. Add explicit relative-phase observers and finite sampling maps into existing
   Phase36 / Fourier owners where the sampling theorem actually matches.
3. Add source-labelled semantic records for modern glosses without promoting
   them into canonical meanings.
4. Test observer adequacy: determine which physical/semantic fibres a declared
   downstream consumer actually needs.
5. Only after an explicit signed encoder is chosen, reuse
   \`WaveAlgorithmLift\`; do not create a parallel wave implementation.


## 11. Existing phase360 owner and common-refinement result

The repository already contains `DASHI.Dynamics.LogisticPolyphaseSelectionBoundary`,
whose `phase360` is the full one-degree chart and whose
`canonicalCRT360Boundary` already records the factorisation

[
360 = 8\cdot9\cdot5.
]

The astrology lane therefore reuses that owner rather than declaring a new
360-state phase type.

The new Agda receipt adds only the exact refinement counts

[
12\cdot30=360,qquad 36\cdot10=360,qquad
5\cdot72=360,
]
[
6\cdot60=360,qquad3\cdot120=360,qquad2\cdot180=360.
]

This is a useful structural result: the ordinary 360-degree chart can serve as a
**shared observation grid** for the zodiac sign/local-degree decomposition,
fivefold sampling, the existing Phase36 grid, and the familiar equal-angle
C2/C3/C6 aspect samples.  It does **not** assert that those source carriers are
isomorphic or dynamically equivalent.

## 12. JPL-calibrated mean-period fixture

NASA/JPL Solar System Dynamics lists sidereal orbital periods in years.  The
current exact regression pins the published decimal literals for Mercury through
Neptune, including

[
T_V=0.61519726,qquad T_E=1.0000174.
]

Source: NASA/JPL Solar System Dynamics, *Planetary Physical Parameters*,
https://ssd.jpl.nasa.gov/planets/phys_par.html .

Using only the ordinary relative-period identity

[
T_{VE}=\left|T_V^{-1}-T_E^{-1}\right|^{-1},
]

the exact-rational regression obtains approximately

[
T_{VE}=1.598689623 {m y}.
]

Five such mean synodic periods are close to, but importantly **not equal to**,
eight Earth sidereal periods.  The committed test requires the relative mismatch
to be below (10^{-3}) and separately requires inequality.  It likewise checks
that (13T_V) is close to but not exactly (8T_E).

This gives the Venus/Earth fivefold picture the correct status:

[
oxed{	ext{near resonance / recurrent phase sampling, not exact physical }C_5}
]

The (C_5) carrier is therefore a finite observer of the recurrent pattern,
not a claim that the full astronomical trajectory closes after five steps.

## 13. Ephemeris adapter boundary

A true `OrbitalObserverFamily` instance still needs a pinned position/velocity
ephemeris (for example JPL Horizons) with explicit:

- body identifiers,
- centre/reference frame,
- epoch/time scale,
- vector or osculating-element convention,
- observer location for Local Space,
- and a reproducible source receipt.

This turn attempted direct Horizons API retrieval, but the available execution
environment could not resolve the API endpoint.  No vector coordinates were
fabricated.  The branch therefore stops at the independently sourced JPL
sidereal-period fixture and keeps the actual state-vector adapter OPEN.

That boundary is intentional: mean-period arithmetic is enough to verify the
near-resonance geometry, but not enough to instantiate geocentric,
heliocentric, Local Space, or epoch-specific synodic longitude observations.
