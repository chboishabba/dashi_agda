# X369 × Leech-LILA resident synthesis: dialectic, pants, and trialectic roadmap

**Date:** 2027-01-02  
**Status:** roadmap addendum / implementation contract  
**Scope:** DASHI `master`, the X369 resident learner, LeechTransformer resident readout, and the comparison with Kornienko's *Geometric Attention* / Sovereign-LILA-E8 preprint.

This document supersedes the earlier informal description of the three E8 lanes as three copies of one wave. The lanes are a typed dialectic/trialectic construction:

```text
participant/appraisal A
          \\
           → mediated interaction Z
          // 
participant/appraisal B
```

The three chart lanes are therefore coupled same-object views, not independent neural channels.

Original Leech-LILA architecture and reported results remain attributed to **Anatolii Kornienko**. DASHI owns the extensions, formal transport, source-preserving interfaces, and resident synthesis described here.

## 1. Target architecture

The intended resident path is:

```text
native source observation
→ T³ local cube
→ dialectic / interaction state
→ three-cube hyperfabric T³(A) × T³(B) × T³(Z)
→ exact native9 state in F₃⁹
→ antipodal-five orbit + retained polarity
→ C₃ / Eisenstein phase transport
→ fibre pull + retained residual
→ three coupled chart waves
→ typed pants seam
→ trialectic attached face / cocycle
→ polarised 24D readout plus retained centres
→ paired GELU / shared geometric cell
→ resident vocabulary head
→ on-device top-k token
```

The carrier remains the source object. E8 is a chart/readout boundary, not a replacement for the native nine-trit/fibre state.

## 2. Correct three-lane interpretation

The existing dialectic/hyperfabric owners distinguish:

- one local T³ interaction cube;
- two independent participant/appraisal cubes;
- the resulting T⁹ / 3⁹ hyperfabric.

The three wave lanes should therefore be named:

| Lane | Typed role | Runtime interpretation |
| --- | --- | --- |
| A | first participant/appraisal fibre | chart-specific wave derived from the first retained hyperfabric component |
| B | second participant/appraisal fibre | chart-specific wave derived from the second retained hyperfabric component |
| Z | interaction/synthesis fibre | mediated wave produced from the dialectic relation, phase, residual, and seam |

The correct relationship is:

```text
W_A = A_A(native9, phase, residual)
W_B = A_B(native9, phase, residual)
W_Z = G(W_A, W_B, seam, phase, residual)
```

`W_Z` must not be implemented as an independently learned third copy. It is the interaction output of the A/B dialectic, with its own retained provenance and residual.

The 24D packet is:

```text
W₂₄ = W_A ‖ W_B ‖ W_Z
```

where each lane is an 8D E8-chart wave. The nine-site Fourier split also retains centres:

```text
nine-site state = μ ⊕ w
                 = R ⊕ R⁸
```

Thus the complete packet is:

```text
24D wave packet + (μ_A, μ_B, μ_Z)
```

The centres may gate chart amplitudes, but they may not be discarded.

## 3. Pants gluing is an interface contract

A pants seam is not established by matching colours, logits, or numerical wave values. The existing five-field `InterfaceMatch` requires equality of:

1. proposition;
2. capacity;
3. phase;
4. wave;
5. openness.

The runtime seam must preserve:

- source scope and object identity;
- selected leg and boundary orientation;
- ordered provenance;
- capacity and phase;
- wave/centre values;
- residual and history;
- consumer-specific readout obligations.

The seam is a typed transport certificate. It does not silently identify complete branch channels or manufacture a new global hyperfabric.

For the three-lane weld:

- two original interface matches may supply the third signature match by transitivity;
- all three real incidences and provenance lists remain;
- a signature-level quotient is allowed only when the consumer factorisation proof is present;
- any omitted source-observable residual must be retained.

## 4. Trialectic is a higher-order face, not a third pairwise edge

The existing trialectic owners distinguish:

- the dyadic/pairwise boundary skeleton;
- the attached irreducible relational two-cell;
- the cocycle/closure condition around the three chart transports.

Therefore:

```text
pairwise A↔B, B↔Z, Z↔A matches
```

do not by themselves prove a coherent trialectic face. The implementation must carry an explicit attached-face witness or a declared negative/refusal.

The chart transport must satisfy a closure condition of the form:

```text
transport_ZA ∘ transport_BZ ∘ transport_AB
  = identity on the retained chart object
```

up to the explicitly declared C₃ phase action and residual. A pairwise colour or activation match that fails this cocycle is not a valid global three-chart state.

## 5. Relation to Sovereign-LILA-E8

The preprint's demonstrated model is a conventional GPT decoder:

```text
tokens
→ 512D embedding
→ 12 independent Transformer layers
   → causal Q/K/V attention
   → one E8 bias direction per head
   → FFN/GELU
   → optional soft E8 quantisation
→ tied 10k vocabulary head
→ logits
```

Its geometric contribution is comparatively thin: a projected E8 root direction biases each attention head, and a soft E8 quantiser may regularise hidden states.

The X369 synthesis uses the same general insight—high-symmetry geometry can guide a compact language model—but changes the substrate:

| Sovereign-LILA-E8 | X369 resident synthesis |
| --- | --- |
| token-indexed continuous hidden state | native9-indexed finite carrier |
| 12 distinct layers | shared geometric cell repeated for D passes |
| one E8 vector per head | A/B/Z coupled 24D polarised wave probe |
| pairwise attention bias | typed fibre/pants/trialectic transport |
| optional soft quantisation | exact phase, polarity, seam, and residual retention |
| ordinary dense vocabulary head | resident structural plus lexical readout |
| 40M parameter checkpoint | compact cache-resident state/rule system |

The LILA checkpoint is therefore prior art, a teacher, or a compatibility comparator—not the resident parameter target.

## 6. Cache/residency target

The carrier and shared cell are intended to remain within the RX 580's approximately 2 MB L2 working-set budget.

The design budget is:

| Object | Target |
| --- | --- |
| packed 196,884-trit carrier | approximately 49 KB at 2 bits/trit |
| native9, polarity, phase, centres, residual | bounded compact state |
| A/B/Z chart and seam metadata | bounded packed tables |
| shared recurrent cell | reused across all logical passes |
| E8 chart primitives | frozen compact tables |
| lexical readout | factored/quantised, not a conventional dense 384×V matrix |
| host transfer | token ID or compact receipt only |

This is a design target, not yet a hardware acceptance result. GPU WebGPU/RADV cannot be instructed to pin a buffer in L2. Acceptance requires timestamped tier measurements and, where available, cache-counter evidence.

## 7. Phased implementation plan

### Phase 0 — source and formal inventory

**Status:** substantially paid.

Reuse the existing owners rather than creating duplicate geometry:

- `Base369Ternary27HypervoxelFabricGeometryExact.agda`
- `Dialectic27ThreeColourPantsSeamExact.agda`
- `TypedHyperfabricPantsGluingBridgeExact.agda`
- `TrialecticAttachedTwoCellExact.agda`
- `Trialectic369RubikRefinementExact.agda`
- `IIT369PantsGluingBridgeExact.agda`
- `X369IndexedRecurrentResidualWeldExact.agda`
- `CanonicalFutureObservableAlgebraExact.agda`
- `X369ConsumerSufficientCompressionNoGoExact.agda`
- `X369TernarySourceMaskPullbackExact.agda`
- `LeechPuncturedNineLearningBridgeExact.agda`
- `Leech369TrialecticWaveLearningArchitectureBidiExact.agda`

### Phase 1 — three-lane wave object

**Deliverables**

1. Define the typed runtime record for:
   ```text
   WaveLane A, WaveLane B, WaveLane Z
   ```
2. Preserve `μ_A, μ_B, μ_Z` and the eight non-DC modes for each lane.
3. Define `W_Z = G(W_A, W_B, seam, phase, residual)`.
4. Prove the 24D-plus-three-centre round trip.
5. Prove that the three lanes retain one native source identity.
6. Add a negative witness for independent-third-copy substitution.

**Acceptance**

- exact inverse/reconstruction;
- centre preservation;
- source and provenance preservation;
- no numeric coincidence promoted to same-object equality.

### Phase 2 — pants/trialectic chart weld

**Deliverables**

1. Instantiate the five-field interface for A/B and the mediated Z leg.
2. Reuse the existing nonvacuous three-leg seam quotient.
3. Attach the trialectic face/cocycle witness.
4. Preserve residual when phase, wave, capacity, or openness fails.
5. Add cyclic C₃ transport and closure receipts.
6. Expose seam refusal as a first-class runtime result.

**Acceptance**

- all five interface fields match on admitted seams;
- pairwise matches do not silently create a face;
- cocycle closure is checked;
- all three original incidences and provenance lists reopen exactly.

### Phase 3 — geometric head integration

**Deliverables**

1. Define a head probe indexed by:
   ```text
   antipodal-five class × retained polarity × C₃ phase × chart lane
   ```
2. Replace “one E8 direction per head” with the structured A/B/Z probe.
3. Define μ gating and chart-specific amplitudes.
4. Preserve paired GELU even/odd channels.
5. Implement CPU and SPV/WGSL versions.
6. Prove CPU/SPV parity for lane order, phase, polarity, centre, and scaling.

**Acceptance**

- exact or bounded-error CPU/SPV parity;
- no chart lane can be read without its source/seam identity;
- inactive or refused lanes cannot contribute silently.

### Phase 4 — native9-to-language weld

**Deliverables**

1. Attach the genuine source-owned token/observation port.
2. Run:
   ```text
   native9
   → recurrent evaluation
   → exact mismatch
   → residual credit
   → candidate elimination/promotion
   → A/B/Z wave packet
   → vocabulary head
   ```
3. Keep the structural head authoritative.
4. Keep the lexical head as a consumer until preservation is demonstrated.
5. Emit routing scores, structural scores, vocabulary logits, and top-k provenance separately.

**Acceptance**

- no six-float substitute;
- exact source address in `[0,3⁹)`;
- carrier/rule mutation receipts;
- source-to-readout same-object or explicit refusal.

### Phase 5 — resident runtime and throughput

**Deliverables**

Timestamp-fenced tiers:

1. structural carrier;
2. wave/E8/centre readout;
3. paired GELU and geometric head;
4. resident lexical scores;
5. GPU top-k;
6. host compatibility/readback.

Each receipt must include:

- working-set byte manifest;
- dtype and packing;
- vocabulary size;
- top-k;
- host-readback bytes;
- backend and device;
- cache/timestamp provenance.

**Acceptance**

- L2 residency is measured, not inferred from arithmetic size;
- 6,436 tok/s is classified by actual tier;
- 10k+ claims are made only for the measured tier.

### Phase 6 — language quality comparison

**Deliverables**

Run matched experiments against the preprint configuration:

- TinyStories;
- 10k vocabulary;
- 512-token context;
- fixed train/dev split;
- equivalent training exposure;
- 512-token coherence;
- 1500-token continuation;
- repetition/loop statistics;
- cross-entropy, perplexity, top-k accuracy;
- structural accuracy and rule-promotion metrics;
- resident throughput.

The preprint's reported results are treated as reported claims until independently reproduced. No grokking or coherence claim transfers from its paper to X369 without the matched run.

### Phase 7 — forensic interpretation

**Deliverables**

The viewer must expose:

```text
native9
→ A/B/Z lane states
→ μ centres
→ phase/polarity
→ pants seam fields
→ trialectic face/cocycle
→ residual
→ rule lifecycle
→ geometric score
→ token logits/top-k
```

A good/bad continuation comparison must identify the first failed seam, phase transport, residual, candidate, or lexical readout—not merely display divergent text.

## 8. Exact remaining lemmas and welds

The following are the real remaining obligations:

1. **Three-lane same-object lemma**  
   Native T⁹/hyperfabric state reconstructs A, B, and mediated Z lanes with retained provenance.

2. **Mediated-Z lemma**  
   The Z wave is produced from the A/B dialectic plus phase, residual, and seam data, not independently guessed.

3. **Centre preservation lemma**  
   `μ_A, μ_B, μ_Z` survive wave projection, chart transport, paired GELU, and readout.

4. **Five-field seam transport lemma**  
   Proposition, capacity, phase, wave, and openness are preserved through the A/B/Z chart map.

5. **Trialectic attached-face lemma**  
   Pairwise seams plus the declared attached two-cell/cocycle produce the admissible three-way face; otherwise the runtime refuses.

6. **C₃ closure lemma**  
   The cyclic chart transports close on the same retained source object, modulo the declared phase/residual action.

7. **24D-plus-centres round-trip lemma**  
   `native9 → W₂₄ + centres → native9` is exact on the admitted source domain.

8. **Head-probe parity lemma**  
   CPU, SPV, and eventual GPU head scores agree in lane order, polarity, phase, centre gating, and scaling.

9. **Source-to-logit factorisation lemma**  
   The lexical output is a valid consumer of the native source state; if not, the missing observable is retained as residual.

10. **Resident working-set lemma**  
    The actual carrier, rules, residuals, chart probes, shared cell, and lexical readout fit the declared L2/L3 budget for a specified dtype/packing.

11. **Matched language benchmark**  
    X369 reproduces the preprint's TinyStories protocol before claiming superiority, compression, or extrapolation.

12. **Causal continuation lemma**  
    Good/bad generation divergence is attributable to an explicit geometric, seam, residual, rule, or readout event.

## 9. Non-goals and refusal boundaries

This roadmap does not:

- identify three E8 charts merely because they are all 8D;
- identify 196,884, 196,560, 19,683, or 24 by cardinality;
- treat the three lanes as independent neural activations;
- turn a pants seam into smooth topology or a physical cobordism;
- treat pairwise compatibility as a trialectic face;
- claim the original 40M LILA model is L2-resident;
- claim that a historical 6,436 tok/s figure included resident vocabulary logits;
- infer native9 addresses from six semantic floats;
- claim the paper's TinyStories results for X369;
- replace the original source with an invented adapter.

## 10. Definition of done

The X369/LILA synthesis is complete when:

1. A/B/Z are emitted from the genuine native source.
2. Z is mediated rather than copied.
3. the five-field pants seam is checked;
4. the trialectic face/cocycle is explicit;
5. all centres, polarity, phase, residual, and provenance survive;
6. the 24D head probe is CPU/SPV-parity checked;
7. the resident lexical head produces real logits/top-k;
8. the working-set manifest and timestamps support the cache claim;
9. matched TinyStories and long-generation results are recorded;
10. the forensic trace identifies causal divergence in geometric terms.

Until then, the architecture is a coherent and strongly specified synthesis, but the language-quality and hardware-residency claims remain runtime acceptance obligations.

## Relevant source owners

- [Base369Ternary27HypervoxelFabricGeometryExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Foundations/Base369Ternary27HypervoxelFabricGeometryExact.agda)
- [Dialectic27ThreeColourPantsSeamExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Reasoning/Dialectic27ThreeColourPantsSeamExact.agda)
- [TypedHyperfabricPantsGluingBridgeExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Reasoning/TypedHyperfabricPantsGluingBridgeExact.agda)
- [TrialecticAttachedTwoCellExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Reasoning/TrialecticAttachedTwoCellExact.agda)
- [Trialectic369RubikRefinementExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Reasoning/Trialectic369RubikRefinementExact.agda)
- [IIT369PantsGluingBridgeExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Biology/IIT369PantsGluingBridgeExact.agda)
- [RecursiveFibreTower.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Cognition/RecursiveFibreTower.agda)
- [TetrationalContextFutureLanguageExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Topology/TetrationalContextFutureLanguageExact.agda)
- [X369IndexedRecurrentResidualWeldExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Cognition/PNF/X369IndexedRecurrentResidualWeldExact.agda)
- [CanonicalFutureObservableAlgebraExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Cognition/PNF/CanonicalFutureObservableAlgebraExact.agda)
- [X369ConsumerSufficientCompressionNoGoExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Cognition/PNF/X369ConsumerSufficientCompressionNoGoExact.agda)
- [X369TernarySourceMaskPullbackExact.agda](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Cognition/PNF/X369TernarySourceMaskPullbackExact.agda)
- [X369E8LeechLILAPantsFullWeld20261128.md](https://github.com/chboishabba/dashi_agda/blob/master/Docs/roadmaps/X369E8LeechLILAPantsFullWeld20261128.md)


## 11. Left/right transport and centre-floor invariant

The continuous SU(3) collar proof supplies a useful pattern for the resident visual and acceptance contract, without importing a continuous Haar theorem into the finite X369 carrier.

In the SU(3) argument:

```text
left/right group translation
→ Haar measure preservation
→ uniform positive good-fibre mass
→ denominator floor z > 0
→ normalized error contraction
```

The X369 analogue is:

```text
left/right chart transport
→ changed lane coordinates
→ preserved same-object seam invariant
→ mediated centre interaction
→ nonzero centre/readout floor
→ stable geometric head score
```

The visual and runtime record must therefore distinguish transported coordinates from invariants. A valid admitted transport may change `W_A` or `W_B`, phase labels, and lane amplitudes, while preserving source identity, the five-field seam signature, centre provenance, and the declared readout transformation.

The three-lane trace should expose:

```text
left action ─────┐
                 ├─ typed pants seam → centre Z
right action ────┘
```

with the following acceptance fields:

- source identity/hash before and after;
- proposition, capacity, phase, wave, and openness;
- centre provenance and attached-face witness;
- centre floor `z > 0` or explicit refusal/residual;
- head-score invariance or a declared equivariant transformation law;
- C₃ cocycle/phase closure.

The SU(3) proof's exact steps are a model for how to close this finite/runtime cut:

1. define the admissible left/right transport;
2. prove the finite transport preserves the declared weight/counting measure or exact seam invariant;
3. construct an explicit positive centre/readout floor;
4. derive a bounded normalized error or score stability constant.

This is an analogy and an acceptance pattern, not a claim that Haar invariance proves X369. The finite counterpart requires an explicit same-object transport lemma.

The standalone prototype is:
[Docs/visuals/X369LeftCentreRightTrialecticTrace.html](../visuals/X369LeftCentreRightTrialecticTrace.html)

It is deliberately labelled illustrative. It visualizes left/right transport, mediated centre recomputation, the 3×8 wave packet, retained centres, seam fields, and invariant/floor status. It must be wired to DuckDB trace rows before being used as runtime evidence.

## 12. Additional exact obligations from the left/right cut

13. **Left/right transport invariance lemma**  
    Admissible left/right chart actions preserve the source identity and declared seam invariant, with any changed coordinates recorded as transport rather than mistaken for new objects.

14. **Mediated-centre stability lemma**  
    The centre wave and centre `μ` are generated by the typed A/B interaction and retain a positive admitted floor `z > 0`, or return an explicit residual/refusal.

15. **Equivariant head-score lemma**  
    Under an admissible left/right action, the geometric head score is invariant or changes by a proved equivariant law. No silent score invariance is assumed.

16. **Normalized error/score bound**  
    Instantiate a concrete finite analogue of the denominator/error argument; prove a uniform bound for the admitted chart family rather than relying on visual similarity.



### SVG composition update

The visual prototype now renders the full composition rather than only the local three-lane trace:

```text
T³(A) × T³(B) × T³(Z)
→ native9 / 3⁹
→ five orbit classes × polarity
→ C₃ phase and +54 hub
→ left / centre / right pants mediation
→ three 8D E₈ lanes + retained centres
→ polarised 24D probe
→ geometric head score
```

It remains an illustrative renderer until connected to DuckDB, but the visual vocabulary now matches the typed architecture and keeps the following distinctions visible:

- the nine-trit fine address is not the nine-state coarse sector;
- the centre Z lane is not the entire +54 Monster summand;
- the three E₈ lanes are coupled A/B/Z views, not independent activations;
- the 24D packet is a consumer readout, not the 196884 carrier;
- the Monster arithmetic is shown as fine plus coarse capacity, not as a representation decomposition.


## 13. Native9-to-trialectic packet weld (2027-01-02)

The repository audit found the finite ingredients already present, but no single typed boundary that carries them into the proposed resident readout. The new leaf

- [X369Native9WaveTrialectic24PacketExact.agda](https://github.com/chboishabba/dashi_agda/blob/roadmap/x369-lila-pants-trialectic-20270102/DASHI/Cognition/PNF/X369Native9WaveTrialectic24PacketExact.agda)

now makes that boundary explicit.

### Admitted packet shape

    NineTrits
      -> (A lane, Z lane, B lane)
      -> three x eight punctured-wave coordinates = 24D
      + one retained centre per lane
      + C3 phase
      + C2 polarity
      + attached trialectic face

The module reuses the existing NineTrits, punctured-nine WaveBlock24, OrientationPolarity, C3, and TrialecticAttachedTwoCell owners. It does not identify the punctured eight-point carrier with E8 roots, with the SU(3) adjoint, or with a language-model logit space.

### What this closes

| Obligation | Status |
| --- | --- |
| Typed A/Z/B lane packet | Implemented as TrialecticWave24Packet |
| Independent DC/centre retention | Implemented in every WaveLane |
| 24D width accounting | Exact 3 x 8 = 24 reuse |
| Native source carried with packet | Implemented by Native9WavePacket |
| C3 phase and polarity retained | Implemented as explicit fields |
| Trialectic attached face retained | Implemented as explicit field |
| Source-preserving chart contract | Required by Native9WaveChartContract.decodeEncode |
| Mediated Z contract | Required by MediatedZContract.mediatedBySameSourceOperation |
| Actual source encoder/decoder | Still unpaid |
| Actual seam-mediated Z implementation | Still unpaid |
| Native9 -> 24D same-object round trip | Still unpaid |
| SU(3)/E8 same-object identification | Not claimed; requires a separate source-backed theorem |

The fail-closed admission receipt is intentionally refused until the source address, centres, phase, polarity, attached face, and round trip are all supplied. This is the correct status for the current runtime: the six-float decoder and a dimension/cardinality match cannot inhabit the contract.

### Remaining implementation order

1. **Source-owned chart instance.** Construct the actual Native9WaveChartContract from the existing three-cube/native9 owner and the punctured-nine centre/residual owner. It must emit A/Z/B lanes, not three copies.
2. **Pants/trialectic mediator.** Implement derivedZ from the typed five-field seam and attached face, with phase, polarity, and residual witnesses retained.
3. **Round-trip witness.** Prove decode (encode source) ≡ just source, including the centre/residual and seam witnesses; reject any projection that loses them.
4. **Continuous chart bridge.** Only after the finite round trip exists, attach the optional three-lane E8/SU(3) readout as a consumer transformation with an explicit equivariance/scale law. No 8D width match may be promoted to an identity.
5. **Runtime trace/ABI.** Emit the packet fields into DuckDB and bind the SPV wave/head path only to an admitted packet; otherwise return the refusal receipt.
6. **Acceptance.** Add Agda 2.9 replay, CPU/SPV parity, timestamped tiers, and matched TinyStories/readout measurements.

This makes the current gap precise: the repo already has the source geometry, phase/polarity, wave arithmetic, and trialectic face owners; the missing item is the inhabited same-object source-to-packet/mediated-Z/round-trip weld, followed by the optional continuous readout bridge.


### Reuse correction

The follow-up audit found that the repository already contains the concrete native Stage13 source chart:

- X369NativeNineStageThirteenChartExact.agda
- X369RecursiveHypervoxelPantsSameObjectExact.agda

The packet leaf now imports and reuses the first of these through Native9Stage13Witness. Its sourceCentral field is constructed by sourceCentralFromNinePlusFour, and its native9RoundTrip and stageFourRoundTrip fields are discharged by the existing nineBidi and fourBidi proofs. This closes the finite native9-to-Stage13 provenance portion of the boundary.

It does not, and must not, pretend that this Stage13 source chart is already a 24D E8/SU(3) chart. The remaining bridge is narrower and explicit:

    native9 + retained Stage13/source residual
      -> A/B boundary lanes
      -> seam-licensed mediated Z lane
      -> three punctured-eight wave lanes
      -> optional E8/SU(3) consumer probe

The source-stage and pants same-object infrastructure is therefore reuse material, not a new theorem to recreate. The unpaid part is the final source-owned lane producer and its round-trip into the existing WaveBlock24 packet, followed by runtime admission.


## 14. Audit correction: the 24D wave/pants bridge already exists

The earlier “remaining implementation order” overstated the missing work. A repository-wide recheck found the following existing source-owned implementation in LeechTransformer:

- scripts/x369_leech24_pants_wave_weld.py
- tests/test_x369_leech24_pants_wave_weld.py
- scripts/x369_full_fabric_pants_source_weld.py
- tests/test_x369_full_fabric_pants_source_weld.py

The 24D script already implements:

1. three labelled native 9-trit legs;
2. one exact 8D punctured-nine Fourier wave per leg;
3. three independently retained source centres;
4. exact 24D wave plus centre3 reopening;
5. five-field pants matching for proposition, capacity, phase, wave, and openness;
6. refusal on every mismatched field;
7. retained original source provenance;
8. explicit non-promotion of E8³ to the Leech lattice, neural hidden state, or arbitrary sheaf glue.

The formal side also already contains:

- X369NativeNineStageThirteenChartExact: native9 plus independent Stage13 residual/centre BIDI;
- X369RecursiveHypervoxelPantsSameObjectExact: retained native fabric, source-central state, residual, and index;
- X369PantsFullFabricSourceWeldExact: source-preserving heterogeneous seam;
- X369PantsThreeLegConsumerCoherenceExact: three-leg incidence/provenance BIDI;
- X369OriginalPantsSheafSourceWeldExact: exact 13-stage local gluing/restriction reuse;
- X369FullNativeE8LeechPriorWeldExact: native9-to-wave/E8 prior boundary and centre-erasure obstruction;
- X369E8TripleLeechGlueObstructionExact: explicit obstruction to calling three unglued E8 blocks a Leech lattice.

### Correct status table

| Area | Correct status |
| --- | --- |
| 3-cube hyperfabric, native9, 3⁹ | Existing exact source geometry |
| Native9 → Stage13 and retained centre | Existing exact BIDI |
| Two/three-leg typed pants seam | Existing formal/source welds |
| Native9 → three 8D waves + three centres | Existing LeechTransformer implementation and regression tests |
| 24D reopening | Existing exact Fourier/source BIDI |
| Five-field seam refusal | Existing executable tests |
| E8 roots/reflections | Existing exact finite prior and residual/nonclosure checks |
| Three E8 blocks = Leech lattice | Explicitly refused; genuine lattice gluing remains absent |
| SU(3) from three lanes | Candidate diagnostic only; metric obstruction remains |
| Monster 196884 identity | Exact typed arithmetic only; no Griess/Monster representation theorem |
| Agda kernel acceptance of the combined new packet | Still requires the requested Agda 2.9 replay |
| Actual checkpoint/source callback | Still requires authenticated runtime admission |
| SPV/DuckDB trace and timestamped readout | Still requires runtime integration |

The immediate roadmap is therefore reduced to acceptance and integration:

1. import the existing source implementation into the packet admission/trace contract;
2. run the Agda 2.9 checks for the combined boundary;
3. bind the source-owned native callback to the target checkpoint;
4. emit the already-defined wave, centre, seam, and provenance fields into DuckDB;
5. prove CPU/SPV parity and produce timestamped resident-readout receipts.

The geometry itself should not be rebuilt. The real remaining question is whether the actual checkpoint emits the source-owned native packet required by the already-existing bridge.


## 15. Pure-math audit correction: reuse Golay, Mathieu, and discrete-to-wave owners

The pure-math audit has been corrected. The repository already contains the relevant finite constructions and must not receive duplicate wrappers:

- discrete-to-wave: `LeechE8PriorStrataBidiExact`, `X369FullNativeE8LeechPriorWeldExact`, the punctured-nine Fourier source BIDI, and the executable `x369_leech24_pants_wave_weld.py`;
- explicit ternary Golay: `ExplicitCode729.agda`, including the systematic ([12,6,6]_3) generator, left inverse, enumeration, Gram and weight receipts;
- Mathieu/monomial action: `MathieuPresentationAction.agda`, including the 132-hexad orbit, code-preserving signed lifts, the central-square receipt, and the explicit non-promotion of abstract group isomorphism;
- concrete binary Golay/Construction-A Leech: `scripts/check_x369_concrete_leech_golay_glue.py`, `tests/test_x369_concrete_leech_golay_glue.py`, the three-(E_8) common-glue checker, and actual coordinate-alignment scripts;
- Base369/Monster 3B sector: `Base369Monster3BActualActionRecognitionBidiExact.agda` and related appraisal/fibre BIDI owners;
- actual VOA/Griess carrier, graded action, trace, and product owners, including `MonsterGradedVOALiteralActionSameObjectBidiExact` and `Monster27GriessNeutralSpokeActualVOAWeldExact`.

The previously-added appraisal-to-ternary-Golay wrapper was removed because it only composed existing maps and would not constitute a new theorem.

### What is actually unproved

The remaining pure-math gap is not “does (729=3^6)?”, not “can six ternary coordinates be encoded by the existing Golay generator?”, and not “does a VOA/Griess carrier exist?”. Those are already represented by source-owned modules.

The open theorem is an action- and product-preserving same-object weld:

1. **Leech-side X369 intertwiner.** Construct a source-specific map from the admitted X369 source/action chart into the concrete Construction-A Leech carrier, and prove that the declared X369 generators transport to the already-certified Leech isometries. The map must preserve lattice membership, norm/bilinear form, and source action; a coordinate bijection or shared cardinality is insufficient.

2. **X369-to-existing-VOA/Griess weld.** Inhabit the selected Base369/3B action recognition and construct the linear map from the X369 appraisal/(mathrm{Fin},90) sector into the already-existing genuine VOA/Griess carrier. Then prove mode-one/Griess product preservation on the selected source span. The missing object is this source-specific map and witness, not the underlying VOA/Griess construction.

3. **Representation-level closure.** Only after (1) or (2) is inhabited can the (196884=(5cdot2)3^9+(3cdot2)3^2) arithmetic be tested against an actual representation decomposition. The arithmetic itself is already exact and is not a representation theorem.

4. **Highest-value finite cut.** The best tractable theorem is the X369 action intertwiner into the existing concrete Leech Construction-A presentation, followed by its compatibility with the existing Base369/3B sector and, where admitted, the existing Griess product. If the source action fails to preserve Leech glue or the Griess product, that obstruction is itself the result.

### Attribution/status rule

Classical ternary Golay, binary Golay, Mathieu, Leech, Conway, Monster, and Griess facts remain attributed to their source owners. DASHI's possible new result is only the source-specific intertwiner, obstruction, or product-preserving equivalence proved for the X369 carrier. No new ([12,6,6]_3), (M_{12}), discrete-to-wave, Leech, VOA, Griess, or Monster claim is promoted from a dimension match.


## 16. Pleccative/Eisenstein audit correction

The repository also already contains the relevant pleccative/Eisenstein work:

- intrinsic fixed-point-free order-three Eisenstein rotation of the original concrete Leech presentation: `scripts/check_pleccative_intrinsic_leech_ramification.py`;
- selected phase-equivariant (3)-adic (E_8^3)-to-intrinsic-Leech transport: `scripts/check_pleccative_e8_leech_phase_3adic_isometry.py`;
- selected punctured-(27) to Golay/Leech (C_6) common-glue and chamber checks: `scripts/check_pleccative_c6_common_glue.py` and its related mixed-glue/normalizer scripts;
- actual selected Leech-actor recognition against the pinned Monster lift: `scripts/check_pleccative_actual_monster_actor_recognition.py`;
- exact pleccative/Eisenstein arithmetic and chart owners in `DASHI/Mathematics/CrossPollination` and the terminal pleccative roadmap.

This changes the status of the proposed bridge. The repo already has much more than an abstract “Eisenstein layer”. It has exact finite and (3)-adic phase transport, selected lattice actors, and source-attributed Leech/Monster checks.

The remaining mathematical distinctions are important:

- the (3)-adic phase-equivariant transport is not yet an integral real (E_8^3)-to-Leech isometry;
- the intrinsic Eisenstein actor does not automatically preserve the selected common glue;
- the (C_6) construction is explicitly a coordinate-index action, not a lattice-vector bijection or Monster lift;
- selected (P,Q) Monster actors are recognised, but the full intrinsic (W) recognition and full Monster intertwiner remain separate;
- the ternary Golay ([12,6,6]_3) code is not literally the same object as a (mathbb Z[omega])-module or the binary Golay Construction-A Leech lattice;
- (196884) becomes a meaningful Eisenstein character calculation only after an actual (X369)-specific action has been transported to the genuine weight-two/Griess representation.

Therefore the highest-value new theorem is now:

[
	ext{X369 source action}
;longrightarrow;
	ext{existing pleccative/Eisenstein actor}
;longrightarrow;
	ext{integral Leech/Monster action}
]

with an explicit intertwiner and a proved obstruction if one of the glue, integrality, source-action, or Griess-product laws fails. No new pleccative, Eisenstein, Golay, Mathieu, Leech, VOA, or Griess construction is needed.


## 17. Max-cut result: selected first-arrow obstruction

The selected first arrow has now been reduced to an executable exact finite
certificate rather than an open prose claim:

[
	ext{X369 source action}
;longrightarrow;
	ext{selected intrinsic Eisenstein actor}
;longrightarrow;
	ext{selected }E_8^3	ext{ common glue}.
]

The new source-owned checker is:

- `scripts/check_x369_pleccative_max_cut.py`;
- report: `Docs/papers/X369PleccativeLeechSelectedPathMaxCut20270102.md`.

It composes the existing intrinsic-Leech and 3-adic phase checkers and fails
closed if their boundary facts change.

### The selected route is obstructed

The existing intrinsic actor is a genuine selected order-three, fixed-point-free
actor on the concrete Leech presentation:

- (W^3=1);
- real fixed rank (0);
- ramified index (3^{12});
- concrete Leech membership and minimum-shell checks pass.

But the same checker supplies an explicit finite witness

[
xin K,qquad Wx
otin K
]

for the selected common (E_8^3) glue/chamber (K). Hence (W(K)
eq K).
It also records that the selected coordinate (C_6) actors do not commute with
(W).

Therefore the selected identification

[
	ext{X369 coordinate }C_6 equiv W
]

cannot be a common-glue-preserving intertwiner for this chart. This is a
specific obstruction to the selected actor/chart choice, not a universal
no-go theorem for every possible integral Leech actor or every possible glue
chart.

### The 3-adic route is local, not integral

The existing phase checker still proves the positive local statement: a
phase-equivariant (E_8^3	oLambda_{24}) transport exists modulo (3^k) at
each checked Newton depth. It explicitly does not produce:

- an integral real (E_8^3	oLambda_{24}) isometry;
- the original common ambient chart identity;
- a Monster intertwiner.

The local result therefore cannot be promoted across the integral/glue
boundary.

### Status after the max-cut

| Boundary | Status |
| --- | --- |
| X369 finite signed source action | Paid: native-grid adjacency and marked-source closure |
| Selected intrinsic Eisenstein actor on concrete Leech | Paid: exact finite actor checks |
| Selected common (E_8^3) glue preservation | **Refuted for this actor/chart by explicit witness** |
| Selected coordinate (C_6) commutation | **Refuted for this actor** |
| Integral real (E_8^3	oLambda_{24}) bridge | Not inhabited; 3-adic only |
| X369-specific Monster actor recognition | Not inhabited |
| X369-specific Griess product preservation | Downstream and not inhabited |
| (196884) character decomposition | Not claimed; arithmetic only |

The max-cut is consequently complete for the selected path: it ends in a
sharp obstruction, not a fabricated positive map.

### Only remaining positive cut

A positive result now requires one new source-specific construction:

1. choose a different integral Leech actor and/or explicit glue chart;
2. map the X369 source generators into it;
3. prove lattice membership, real bilinear-form/norm preservation, and
   generator intertwining;
4. only then attach the existing Monster/VOA/Griess carrier and test the
   pants/trialectic product law;
5. only after that run the (196884) representation/character calculation.

If no alternative actor preserves the required source action and glue, the
next theorem is the universal obstruction obtained by quantifying over the
remaining certified actor family. The current result does not silently make
that stronger claim.


## 18. Double-check correction: actors exist; source alignment does not

A follow-up repository-wide audit narrows the remaining claim further.

The repository already contains multiple concrete integral Leech actors and
lifts:

- Golay sign and cyclic lattice actions in
  `scripts/check_x369_concrete_leech_golay_glue.py`;
- discriminant/central-extension lifts in
  `scripts/check_x369_leech_discriminant_central_weld.py`;
- selected (P,Q) coordinate actors and their actual Monster-lift recognition;
- the intrinsic (W) Eisenstein actor and its selected normalizer.

Therefore “find an alternative integral actor” is not the missing discovery.
The real missing construction is:

[
	ext{X369 signed source generators}
longrightarrow
	ext{one existing certified Leech actor family}
]

with the full source-specific proof of lattice membership, real
bilinear-form preservation, glue action, and generator intertwining.

The existing
`DASHI.Moonshine.Base369Ternary27SignedSymmetryMonsterIntertwinerExact`
does provide a finite ternary phase-conjugation intertwiner, but its boundary
explicitly refuses to promote that result to action recognition, Leech
transport, or a full Monster intertwiner.

The same correction applies downstream:

- `Base369Monster3BActualActionRecognitionBidiExact.agda` composes an
  actual-sector recognition **when supplied**, but its canonical boundary
  records `actualActionRecognitionInhabitedHere = false`;
- `Base369Monster3BSingleActionProducerBidiExact.agda` still requires the
  same literal eigenspace recognition;
- `Monster27GriessNeutralSpokeActualVOAWeldExact.agda` defines
  `SameVOAGriessUnitSource` conditionally, including explicit mode-one/Griess
  product preservation, but no X369-specific inhabitant is present;
- the existing Griess/VOA product owners are therefore paid as interfaces, not
  as the missing X369 source map.

### Revised exact status

| Supposed gap | Correct status |
| --- | --- |
| Integral Leech actors exist | **Already paid** |
| Selected intrinsic (W) preserves selected common glue | **Refuted by witness** |
| Some alternative actor/glue might work | **Open** |
| X369 generators aligned to an existing actor | **Still missing** |
| X369 action transported into genuine Griess carrier | **Still missing** |
| Griess product preservation for that transported source | **Still missing** |
| Universal no-go over all certified actors | **Not proved** |

So the selected-path max-cut remains complete as an obstruction, but the
remaining positive cut is now stated correctly: **actor selection is available;
source-action alignment is the unpaid theorem**.


## 19. Finite candidate-family audit: coordinate C6 and Eisenstein W remain separate

The repository already owns the explicit coordinate (C_6) family and the
intrinsic fixed-point-free order-three Eisenstein actor. A new finite audit
records their exact separation:

- `P^i Q^j), for (0 \le i < 3) and (0 \le j < 2), preserve the selected
  common-glue presentation and commute with one another;
- the order-three member of that family has nonzero real fixed rank, so it is
  not a fixed-point-free Eisenstein complex structure;
- (W) and (W^2) are order-three real isometries with fixed rank zero, but
  fail the selected common-glue preservation and the selected (P,Q)
  commutation boundary.

The executable audit is
`scripts/check_x369_pleccative_candidate_family.py`; its written result is
`Docs/papers/X369PleccativeCandidateFamilyAudit20270102.md`.

| Checked family | Common glue | Mutual (C_6) commutation | Fixed-point-free order-three actor |
| --- | ---: | ---: | ---: |
| (P^iQ^j) | yes | yes | no |
| (W,W^2) | no | no | yes |

This closes the remaining **actor-discovery** claim for the explicit candidates
already in the repository. It does not enumerate (mathrm{Co}_0), and it
does not prove a universal obstruction.

The remaining first-arrow obligation is now exactly source alignment:

1. map the existing X369 generators
   ({	exttt{sourceRotate},	exttt{sourceMirror},	exttt{sourceNegative}})
   into one wider certified Leech actor family;
2. prove lattice membership, real bilinear-form/norm preservation, glue
   transport, and generator intertwining;
3. if the actor family is finite and explicitly bounded, discharge it by an
   exhaustive certificate; otherwise retain the result as a selected-family
   theorem rather than a universal claim.

The finite grid laws of
`DASHI/Cognition/PNF/X369OriginalSignedSourceGridAutomorphismExact.agda`
already pay native adjacency and marked-source closure. They explicitly do not
pay a Leech action. Monster/VOA/Griess transport and the (196884)
representation calculation remain downstream of this source-action boundary.


## 20. Source-group/frame-shape cut

The exact signed matrices induced by
`X369OriginalSignedSourceGridAutomorphismExact.agda` are now recorded by
`scripts/check_x369_source_group_frame_shapes.py`.

With (r(x,y,z)=(y,z,x)), (s(x,y,z)=(z,y,x)), the source matrices are

[
R=\operatorname{diag}(r,r,r),\qquad
S=\operatorname{diag}(s,-s,s),\qquad
N=-I_9.
]

They satisfy

[
R^3=S^2=N^2=1,qquad SRS=R^{-1},qquad [N,R]=[N,S]=1.
]

Therefore the exact generated source group is

[
\langle R,S,N\rangle \cong S_3\times C_2,
qquad |\langle R,S,N\rangle|=12.
]

The (9)-dimensional source representation has:

| Generator/type | Order | Trace | Fixed rank | Characteristic polynomial |
| --- | ---: | ---: | ---: | --- |
| (R) | 3 | 0 | 3 | ((x-1)^3(x^2+x+1)^3) |
| (S) | 2 | 1 | 5 | ((x-1)^5(x+1)^4) |
| (N) | 2 | -9 | 0 | ((x+1)^9) |
| (RN) | 6 | 0 | 0 | ((x+1)^3(x^2-x+1)^3) |

As an (S_3\times C_2) representation, it decomposes as

[
\bigl(2\,\mathbf 1_{S_3}\oplus\operatorname{sgn}_{S_3}
\oplus3\,\operatorname{std}_{S_3}\bigr)
\otimes\operatorname{sgn}_{C_2}.
]

Its minimal faithful integral real representation has dimension (3)
((2)-dimensional (S_3) standard representation plus the (C_2) sign line).

### Consequence for the existing (P,Q) family

The existing (P,Q) actors generate an abelian (C_6). Therefore they cannot
realise the full source triple: if (R) maps to the nontrivial order-three
element (P) or (P^2), every candidate image of (S) inside
(langle P,Qangle) commutes with it, contradicting (SRS=R^{-1}).

This is stronger than the earlier “fixed-point-free versus glue-preserving”
separation: the checked (P,Q) family is structurally too small for the
non-abelian source action, independently of lattice membership.

### Co(_0) frame-shape comparison

For an order-three orthogonal operator in (24) dimensions, fixed rank (f)
gives characteristic polynomial

[
(x-1)^f(x^2+x+1)^{(24-f)/2}.
]

The standard Co(_0) order-three frame-shape data include fixed ranks
(12,8,6) (traces (6,0,-3)) and the fixed-point-free Eisenstein case
(f=0) (trace (-12), characteristic polynomial
((x^2+x+1)^{12})). The source (R) has fixed rank (3), so it is not itself
a (24)-dimensional Co(_0) class; any Leech comparison requires a
(15)-dimensional complement.

In particular, the intrinsic fixed-point-free (W) cannot contain the
(9)-dimensional source representation as an invariant subrepresentation:
(W) has fixed rank (0), whereas (R) already has three fixed directions.
This is a necessary representation-level obstruction, not yet a nonlinear
finite-state no-go theorem.

The frame-shape reference is the published Co(_0) table in
[Höhn--Mason, Table 1](https://web.math.sinica.edu.tw/bulletin_ns/20192/2019204.pdf#page=12);
the repository audit remains the source-owned computation and does not promote
the external table into a new DASHI theorem.

### Revised first-arrow status

The explicit coordinate (C_6) family is now ruled out for two independent
reasons:

1. it is abelian, while the source group is (S_3\times C_2);
2. its order-three actor is not fixed-point-free, while (W) is fixed-point-free
   but cannot contain the source (R) invariantly.

The remaining positive/negative cut is therefore narrower:

- search for a **non-abelian** certified Co(_0) triple satisfying the
  (S_3\times C_2) relations and the source frame/trace constraints; or
- prove that no such triple preserves the selected glue and source map.

This still does not constitute a universal Co(_0) obstruction. It closes the
existing (P,Q) candidate family and excludes the fixed-point-free (W) route
under the invariant-linear-subspace interpretation.


## 21. Non-abelian (Co_0) triple: found, then excluded at the requested boundary

The repository already contained the non-abelian concrete-Leech candidate that
the preceding Section 20 left as the next search target:

[
(W_L,S_L,-I_{24}).
]

The intrinsic order-three actor (W_L) and the committed signed normalizer
involution (S_L) satisfy

[
W_L^3=1,quad S_L^2=1,quad S_LW_LS_L=W_L^2,
]

and the central (-I_{24}) gives (S_3	imes C_2). The existing normalizer
and ramification checkers verify concrete Construction-A Leech membership for
these maps.

This resolves the **existence of a non-abelian Leech-side triple**. It does
not resolve the requested X369 weld:

1. (W_L) has an explicit committed witness (xin K) with
   (W_Lx
otin K), where (K) is the selected old (E_8^3) common-glue
   chamber. Therefore the triple is not (K)-preserving.
2. The literal X369 source matrices
   (R=operatorname{diag}(r,r,r)), (S=operatorname{diag}(s,-s,s)),
   (N=-I_9) have (R)-fixed rank (3), while (W_L) has fixed rank
   (0). Hence no injective linear intertwiner can send sourceRotate to
   (W_L).
3. The source (S_3)-character is
   (2mathbf 1+operatorname{sgn}+3operatorname{std}), while the selected
   ((W_L,S_L)) target has character ((24,-12,0)), namely
   (12operatorname{std}). The target contains no trivial or sign summand.

The exact reusable audit is
`scripts/check_x369_co0_s3c2_selected_glue.py`, with the detailed result in
`Docs/proofs/X369Co0S3C2SelectedGlueIntertwinerAudit20270102.md`.

### Updated first-arrow status

| Boundary | Status |
| --- | --- |
| Non-abelian concrete-Leech (S_3	imes C_2) candidate | **Found in-repo** |
| Full concrete-Leech membership | **Existing checks paid** |
| Selected old (E_8^3) glue preservation | **Excluded for (W_L)** |
| Literal X369 source intertwiner | **Excluded for ((W_L,S_L,-I_{24}))** |
| Glue-preserving (P,Q) family | **Paid but abelian; cannot realise source (S_3)** |
| Universal (Co_0) no-go | **Still not claimed** |

This is not a universal obstruction over all (Co_0) conjugacy classes. It is
the maximal honest result from the committed candidate families: the repo has a
non-abelian triple, but no committed triple currently satisfies all three
conditions simultaneously—selected (K), literal X369 source matrices, and
(S_3	imes C_2) relations.

The remaining choice is explicit:

- change the glue boundary to the (W_L)-invariant (2B) core and redesign the
  source representation accordingly; or
- keep the literal source and selected (K), then enumerate/prove the
  stabilizer of (K) for a universal stabilizer-level exclusion or a new
  compatible triple.


## 22. Consumer Step 1: primitive-Leech discriminant classification paid

The first consumer cut is implemented by
`scripts/check_x369_primitive_leech_discriminant.py` and documented in
`Docs/proofs/X369PrimitiveLeechDiscriminantClassification20270103.md`.

For the primitive closure `L` of the positive rank-six punctured-sector image,
the exact certificate is:

| item | result |
| --- | --- |
| rank | `6` |
| discriminant | `15552 = 2^6 · 3^5` |
| Smith invariants | `(2, 2, 6, 6, 6, 18)` |
| `L*/L` | `Z/2 ⊕ Z/2 ⊕ (Z/6)^3 ⊕ Z/18` |
| discriminant form | `q([x]) = xᵀG⁻¹x mod 2Z` |
| minimum norm | `4` |
| kissing number | `12` (`8` two-four, `4` octad) |
| actor descent | `W_L` and `S_L` preserve `G` and the discriminant relations |

The exact shell pairwise inner-product multiset is
`{-4: 6, -2: 12, 0: 36, +2: 12}`. A named catalogue isometry class is
deliberately not asserted: determinant and shell data are invariants, not a
complete classification certificate. This also closes the casual direct
`A₂³` identification without inventing a replacement name.

### Consumer phase status

| phase | status | next paid object |
| --- | --- | --- |
| 1. lattice/discriminant classification | **complete for selected `L`** | none |
| 2. QEC adapter | open | 2-/3-primary form, isotropic subgroups, rate/distance |
| 3. GRQFT adapter | downstream | coarse observable factorisation |
| 4. KK / `E₆` / `SU(3)` adapter | downstream | inner-product/Haar/Wilson pushforward |
| 5. periodic-table adapter | downstream | physical-realisation contract |

The next max-cut is Step 2, beginning with the 3-primary discriminant form.
No QEC threshold or physics claim is promoted by this classification alone.


## 23. Consumer Step 2: 3-primary isotropic cut

The 3-primary discriminant form is now enumerated by
`scripts/check_x369_primitive_leech_3primary.py`, with the result recorded in
`Docs/proofs/X369PrimitiveLeech3PrimaryIsotropicCut20270103.md`.

The exact finite result is:

| object | result |
| --- | --- |
| `D₃` | `(Z/3)^3 ⊕ Z/9`, order `243`, exponent `9` |
| `D₃[3]` | `(Z/3)^4`, order `81` |
| q-zero elements | `27` in `D₃`, `27` in `D₃[3]` |
| q-isotropic subgroup sizes | `1`, `3`, and `9` |
| maximal isotropic subgroups | `4`, all order `9` |
| actor-invariant isotropic subgroups | trivial plus one order-`3` subgroup |
| actor-invariant maximal isotropic subgroup | **none** |

The unique nontrivial invariant subgroup is setwise fixed by both `W_L` and
`S_L`; its nonzero elements are fixed by `W_L` and exchanged by `S_L`. It
produces an even overlattice of discriminant `1728`. The maximal isotropic
extensions would have discriminant `192`, but all four fail full selected-actor
invariance.

### Revised consumer status

Step 2 now has a precise negative boundary for the strongest symmetric route:
there is no `W_L/S_L`-invariant maximal isotropic subgroup of this selected
3-primary discriminant form. This is not a QEC no-go theorem. The remaining
adapter choices are to use the invariant order-`3` subgroup, define a different
symplectic/physical structure, or relax full actor invariance before measuring
rate, distance, or thresholds.
