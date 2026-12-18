module DASHI.Biology.SpectralMemoryIncrementalCacheExact where

open import DASHI.Core.Prelude using (_≡_; refl; sym; trans; cong)
import DASHI.Biology.SpectralMemoryAttributionExact as Attr

-- Johl Brown rotational memory proposal; DASHI cache correspondence.
-- Classical locality of extensional functions and comparison envelopes.
-- This is the abstract pointwise cache contract, not a floating FFT proof.

record CacheContract (Pair Source Kernel : Set) : Set₁ where
  field
    restrict : Source → Pair → Source
    compile : Source → Kernel
    before after : Source
    oldCache newCache : Pair → Kernel
    oldSound : (p : Pair) → oldCache p ≡ compile (restrict before p)
    newSound : (p : Pair) → newCache p ≡ compile (restrict after p)

unchangedPair : {P S K : Set} (c : CacheContract P S K) (p : P) →
  CacheContract.restrict c (CacheContract.before c) p ≡
  CacheContract.restrict c (CacheContract.after c) p →
  CacheContract.oldCache c p ≡ CacheContract.newCache c p
unchangedPair c p same =
  trans (CacheContract.oldSound c p)
    (trans (cong (CacheContract.compile c) same)
      (sym (CacheContract.newSound c p)))

-- The admission invariant is a typed predicate on every updated source.
-- A consumer certificate valid on the entire envelope can be reused;
-- this does not manufacture the analytic producer for that certificate.
record EnvelopeContract (Source Certificate : Set) : Set₁ where
  field
    Within : Source → Set
    Valid : Certificate → Source → Set
    certificate : Certificate
    uniform : (s : Source) → Within s → Valid certificate s

reuseCertificate : {S C : Set} (c : EnvelopeContract S C) (s : S) →
  EnvelopeContract.Within c s →
  EnvelopeContract.Valid c (EnvelopeContract.certificate c) s
reuseCertificate c s member = EnvelopeContract.uniform c s member

-- Recompilation is also an attribution-preserving rechart.
compileKeepsAttribution : {S K : Set} (f : S → K) (s : Attr.AttributedFibre S) →
  Attr.provenance (Attr.rechart f s) ≡ Attr.provenance s
compileKeepsAttribution = Attr.rechartKeepsProvenance
