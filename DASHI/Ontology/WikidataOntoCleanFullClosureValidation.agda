{-# OPTIONS --safe #-}
module DASHI.Ontology.WikidataOntoCleanFullClosureValidation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool using (true)

open import DASHI.Ontology.WikidataOntoCleanFullClosureExact

p0P7ClosureRegression : P0P7ProofBundle
p0P7ClosureRegression = canonicalP0P7ProofBundle

p0NotationRegression : ontocleanSignCount ≡ 3
p0NotationRegression = ontocleanSignCountIsThree

ternaryAntipodeRegression :
  metaSignAntipode positive ≡ anti
ternaryAntipodeRegression = refl

pAdicPushPopRegression :
  TriadicFrameAddress.R.base ≡ 3
pAdicPushPopRegression = TriadicFrameAddress.baseIsThree

p7ReviewGateRegression :
  reviewRequired q1370598RoleConstitutionCandidate ≡ true
p7ReviewGateRegression = pilotHumanReviewIsPerRow

qleverRowCountRegression :
  exportedRowCount qleverReceipt ≡ 17
qleverRowCountRegression = qleverReceiptHasExpectedRows

qleverExportHashRegression :
  exportedDataSha256 qleverReceipt
  ≡ "1b4cf8506aae18f7327d4b4de42a53f3451dd157afadc893a729e2afd0e18e07"
qleverExportHashRegression = refl
