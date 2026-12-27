# Yang–Mills literal physical-payment audit

This is the current boundary for the requested B2/L5 cut.

## Gate order

```
literal Wilson localization
  -> localized shell-charge payment
  -> CMP116 same-object response and normalization
  -> physical KP convergence
  -> OS reflection positivity
  -> transfer matrix
  -> continuum scaling
```

## What the repository already has

- finite source-first Wilson jet and mixed-log identities;
- the shell majorant and elementary mixed-log arithmetic;
- compiler adapters into R341/R342/R454;
- physical KP data records and terminal consumers;
- reflection-positivity and transfer-matrix harnesses;
- source ownership and fail-closed proof-level labels.

## What is not inhabited

### 1. Literal pointwise Wilson localization

The required field is the exact same-source bound in
`BalabanLiteralTwoWilsonSourceFirstJetLocalizationExact`:

[
|J_W(x)| le C_{m loc}e^{-m_0,d(x,operatorname{supp}J_W)}.
]

The finite shell majorant does not prove this estimate. It only consumes it.

### 2. Localized shell-charge payment

The required shell sum must be over the actual physical marked Wilson source and
must be bounded by the existing rooted-shell envelope, uniformly in cutoff and
volume. A generic polymer or zero-source witness would not satisfy this
obligation.

### 3. CMP116 same-object response/normalization

`BalabanCMP116R281SourceResponseSameObjectRound342Exact` exposes the exact
field `sourceMagnitudeIsSelectedMixedLogMagnitude`; the field remains
conditional. The identity must preserve the original source, cutoff, scale,
volume, directions, marks and normalization. A representation-level adapter is
not payment.

### 4. Physical KP

`BalabanLiteralTwoWilsonSourceFirstPhysicalKPExact` constructs the KP data
shape from physical coordinates, but still requires the actual rooted
incompatible-neighbour sum, cluster expansion objects, partition nonzero proof,
and published theorem application on that same source.

### 5. OS, transfer matrix and continuum

These downstream surfaces must remain inactive until the four source payments
above are inhabited. Existing harnesses are diagnostics and assembly
interfaces; they do not supply reflection positivity or the (a	o0),
(V	oinfty) theorem.

## Exact completion condition

The requested proof cannot be completed from the current repository state
without a new mathematical source theorem giving the literal same-carrier
bounds. The fail-closed Agda ledger
`BalabanPhysicalPaymentGateAuditExact.agda` records every gate as false.
No toy source, abstract conditional record, or generic transport lemma is
substituted for the missing physical estimate.

The next legitimate proof target is therefore the original-Wilson
same-source pointwise localization theorem, with the CMP116 payment held
downstream until that theorem is available.


## Character-expansion proof skeleton

Added `DASHI/Physics/YangMills/SameCarrierOriginalWilsonLocalizationExact.agda` and wired its canonical conditional object into `BalabanPhysicalPaymentGateAuditExact.agda`.

The skeleton separates:

1. character coefficient bounds for the actual SU(2)/SU(3) Wilson plaquette weight;
2. Haar-link selection and connected surface/area lower bounds;
3. surface-animal and representation-sum counting;
4. the resulting pointwise and shell exponential formulas.

The object is explicitly marked strong-coupling-only and unproved. A finite
strong-coupling localization theorem would not by itself close the Clay
weak-coupling continuum limit, so KP, OS, transfer-matrix and continuum flags
remain false until the same-source estimates and the RG scaling bridge are
actually inhabited.
