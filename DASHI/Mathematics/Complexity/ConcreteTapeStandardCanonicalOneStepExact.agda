module DASHI.Mathematics.Complexity.ConcreteTapeStandardCanonicalOneStepExact where

------------------------------------------------------------------------
-- CANONICAL CONCRETE ROW PROJECTION -> EXACT STANDARD ONE STEP
--
-- This file identifies the canonical `ExactlyOneHead` projection with the
-- intrinsic interior projection used by the already-paid one-step weld.  It
-- then proves that the canonical projections of the actual before/after rows
-- are related by one literal `standardNext` step.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; cong₂)

cong₄ :
  ∀ {A B C D E : Set}
    {a a' : A} {b b' : B} {c c' : C} {d d' : D}
    (f : A → B → C → D → E) →
    a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' →
    f a b c d ≡ f a' b' c' d'
cong₄ f refl refl refl refl = refl

import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as Local
import DASHI.Mathematics.Complexity.ConcreteTapeWellFormedConfigurationExact as WF
import DASHI.Mathematics.Complexity.ConcreteTapeLocalityCharacterizationExact as Character
import DASHI.Mathematics.Complexity.PNotEqualsNPConcreteTapeRuleKeyDeterminismExact as Determinism
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as Standard
import DASHI.Mathematics.Complexity.ConcreteTapeStandardOneStepExact as OneStep
import DASHI.Mathematics.Complexity.ConcreteTapeStandardCanonicalProjectionExact as Canonical

standardConfigTransport :
  ∀ {State Symbol : Set}
    {standardMachine : Standard.StandardSingleTapeMachine State Symbol}
    {left left' right right' write : Symbol}
    {target : State}
    {prefix prefix' suffix suffix' : List Symbol} →
  left ≡ left' → prefix ≡ prefix' → right ≡ right' → suffix ≡ suffix' →
  Standard.standard-configuration
    {machine = standardMachine}
    (write ∷ left ∷ prefix) target right suffix
  ≡
  Standard.standard-configuration
    {machine = standardMachine}
    (write ∷ left' ∷ prefix') target right' suffix'
standardConfigTransport refl refl refl refl = refl

------------------------------------------------------------------------
-- The two proof-directed plain-symbol erasures are definitionally coherent.
------------------------------------------------------------------------

plainSymbols-coherent :
  ∀ {State Symbol : Set} {cells}
    (plain : WF.PlainCells {State} {Symbol} cells) →
  Canonical.plainCellsToSymbols plain ≡ OneStep.plainSymbols plain
plainSymbols-coherent WF.plainNil = refl
plainSymbols-coherent (WF.plainCons rest)
  rewrite plainSymbols-coherent rest = refl

farLeftSymbols-transport :
  ∀ {State Symbol : Set} {cells cells'}
    (eq : cells ≡ cells')
    (left : WF.PlainCells {State} {Symbol} cells)
    (right : WF.PlainCells {State} {Symbol} cells') →
  OneStep.farLeftSymbols left ≡ OneStep.farLeftSymbols right
farLeftSymbols-transport refl WF.plainNil WF.plainNil = refl
farLeftSymbols-transport refl
    (WF.plainCons {symbol = symbol} left)
    (WF.plainCons right) =
  cong
    (λ symbols → Local.append symbols (symbol ∷ []))
    (farLeftSymbols-transport refl left right)

plainSymbols-transport :
  ∀ {State Symbol : Set} {cells cells'}
    (eq : cells ≡ cells')
    (left : WF.PlainCells {State} {Symbol} cells)
    (right : WF.PlainCells {State} {Symbol} cells') →
  OneStep.plainSymbols left ≡ OneStep.plainSymbols right
plainSymbols-transport refl WF.plainNil WF.plainNil = refl
plainSymbols-transport refl
    (WF.plainCons {symbol = symbol} left)
    (WF.plainCons right) =
  cong (λ symbols → symbol ∷ symbols)
    (plainSymbols-transport refl left right)

------------------------------------------------------------------------
-- Canonical projection of a literal interior-shaped row.
------------------------------------------------------------------------

canonicalInteriorShape :
  ∀ {machine}
    {prefix suffix}
    {left read right : Local.Symbol machine}
    {q : Local.State machine}
    (prefixPlain : WF.PlainCells prefix)
    (suffixPlain : WF.PlainCells suffix) →
  Canonical.canonicalProjectionCells
      (WF.prependPlain prefixPlain
        (WF.plainBefore
          (WF.headHere (WF.plainCons suffixPlain))))
  ≡
  Standard.standard-configuration
    (left ∷ OneStep.farLeftSymbols prefixPlain)
    q read
    (right ∷ OneStep.plainSymbols suffixPlain)
canonicalInteriorShape WF.plainNil suffixPlain
  rewrite plainSymbols-coherent suffixPlain = refl
canonicalInteriorShape
    (WF.plainCons {symbol = symbol} prefixPlain) suffixPlain
  = trans
      (cong
        (Canonical.appendSymbolFarLeft symbol)
        (canonicalInteriorShape prefixPlain suffixPlain))
      refl

-- Any genuine interior witness projects to exactly the existing intrinsic
-- standard before-configuration.
canonicalProjectionOfInterior :
  ∀ {machine row}
    (interior : Character.InteriorHeadConfiguration machine row) →
  Canonical.canonicalProjection (Character.interiorHeadIsUnique interior)
    ≡ OneStep.standardBeforeOfInterior interior
canonicalProjectionOfInterior interior =
  trans
    (Canonical.canonicalProjection_transport
      (Character.rowShape interior)
      (Character.interiorHeadIsUnique interior)
      (WF.prependPlain
        (Character.prefixPlain interior)
        (WF.plainBefore
          (WF.headHere
            (WF.plainCons (Character.suffixPlain interior))))))
    (canonicalInteriorShape
      {left = Character.leftSymbol interior}
      {read = Character.readSymbol interior}
      {right = Character.rightSymbol interior}
      {q = Character.headState interior}
      (Character.prefixPlain interior)
      (Character.suffixPlain interior))

------------------------------------------------------------------------
-- Direction-specific canonical projections of the concrete after row.
------------------------------------------------------------------------

canonicalAfterLeftShape :
  ∀ {machine}
    {prefix suffix}
    {left right write : Local.Symbol machine}
    {target : Local.State machine}
    (prefixPlain : WF.PlainCells prefix)
    (suffixPlain : WF.PlainCells suffix) →
  Canonical.canonicalProjectionCells
    (WF.prependPlain prefixPlain
      (WF.headHere
        (WF.plainCons (WF.plainCons suffixPlain))))
  ≡
  Standard.standard-configuration
    (OneStep.farLeftSymbols prefixPlain)
    target left
    (write ∷ right ∷ OneStep.plainSymbols suffixPlain)
canonicalAfterLeftShape WF.plainNil suffixPlain
  rewrite plainSymbols-coherent suffixPlain = refl
canonicalAfterLeftShape
    (WF.plainCons {symbol = symbol} prefixPlain) suffixPlain
  = trans
      (cong
        (Canonical.appendSymbolFarLeft symbol)
        (canonicalAfterLeftShape prefixPlain suffixPlain))
      refl

canonicalAfterStayShape :
  ∀ {machine}
    {prefix suffix}
    {left right write : Local.Symbol machine}
    {target : Local.State machine}
    (prefixPlain : WF.PlainCells prefix)
    (suffixPlain : WF.PlainCells suffix) →
  Canonical.canonicalProjectionCells
    (WF.prependPlain prefixPlain
      (WF.plainBefore
        (WF.headHere (WF.plainCons suffixPlain))))
  ≡
  Standard.standard-configuration
    (left ∷ OneStep.farLeftSymbols prefixPlain)
    target write
    (right ∷ OneStep.plainSymbols suffixPlain)
canonicalAfterStayShape = canonicalInteriorShape

canonicalAfterRightShape :
  ∀ {machine}
    {prefix suffix}
    {left right write : Local.Symbol machine}
    {target : Local.State machine}
    (prefixPlain : WF.PlainCells prefix)
    (suffixPlain : WF.PlainCells suffix) →
  Canonical.canonicalProjectionCells
    (WF.prependPlain prefixPlain
      (WF.plainBefore
        (WF.plainBefore
          (WF.headHere suffixPlain))))
  ≡
  Standard.standard-configuration
    (write ∷ left ∷ OneStep.farLeftSymbols prefixPlain)
    target right
    (OneStep.plainSymbols suffixPlain)
canonicalAfterRightShape WF.plainNil suffixPlain
  rewrite plainSymbols-coherent suffixPlain = refl
canonicalAfterRightShape
    (WF.plainCons {symbol = symbol} prefixPlain) suffixPlain
  = trans
      (cong
        (Canonical.appendSymbolFarLeft symbol)
        (canonicalAfterRightShape prefixPlain suffixPlain))
      refl

-- Canonical projection of the actual relational after-row is exactly the
-- existing directional `standardAfterOfRule`.
characterInteriorPrefixExact :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Character.prefix (Character.wellFormedStepBeforeInterior wellFormed)
    ≡ Local.prefix (WF.occurrence (WF.wellFormedOccurrence wellFormed))
characterInteriorPrefixExact wellFormed
    with Local.ruleIsConfigured (WF.step wellFormed)
... | Local.realizes-left = refl
... | Local.realizes-stay = refl
... | Local.realizes-right = refl

characterInteriorSuffixExact :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Character.suffix (Character.wellFormedStepBeforeInterior wellFormed)
    ≡ Local.suffix (WF.occurrence (WF.wellFormedOccurrence wellFormed))
characterInteriorSuffixExact wellFormed
    with Local.ruleIsConfigured (WF.step wellFormed)
... | Local.realizes-left = refl
... | Local.realizes-stay = refl
... | Local.realizes-right = refl

realizedLeft :
  ∀ {machine rule window} →
  Local.RuleRealizesWindow machine rule window →
  Local.Symbol machine
realizedLeft (Local.realizes-left {leftSymbol = left}) = left
realizedLeft (Local.realizes-stay {leftSymbol = left}) = left
realizedLeft (Local.realizes-right {leftSymbol = left}) = left

realizedRight :
  ∀ {machine rule window} →
  Local.RuleRealizesWindow machine rule window →
  Local.Symbol machine
realizedRight (Local.realizes-left {rightSymbol = right}) = right
realizedRight (Local.realizes-stay {rightSymbol = right}) = right
realizedRight (Local.realizes-right {rightSymbol = right}) = right

realizedLeft-right-normal :
  ∀ {machine q q' a b left right}
    (configured : Local.RuleRealizesWindow machine
      (Local.tape-rule q a q' b Local.moveRight)
      (Local.six-cell-window
        (Local.plain left) (Local.headed q a) (Local.plain right)
        (Local.plain left) (Local.plain b) (Local.headed q' right))) →
  realizedLeft configured ≡ left
realizedLeft-right-normal (Local.realizes-right) = refl

realizedRight-right-normal :
  ∀ {machine q q' a b left right}
    (configured : Local.RuleRealizesWindow machine
      (Local.tape-rule q a q' b Local.moveRight)
      (Local.six-cell-window
        (Local.plain left) (Local.headed q a) (Local.plain right)
        (Local.plain left) (Local.plain b) (Local.headed q' right))) →
  realizedRight configured ≡ right
realizedRight-right-normal (Local.realizes-right) = refl

realizedTarget :
  ∀ {machine rule window} →
  Local.RuleRealizesWindow machine rule window →
  Local.State machine
realizedTarget {rule = rule} _ = Local.targetState rule

realizedSource :
  ∀ {machine rule window} →
  Local.RuleRealizesWindow machine rule window →
  Local.State machine
realizedSource {rule = rule} _ = Local.sourceState rule

characterInteriorLeftExact :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Character.leftSymbol (Character.wellFormedStepBeforeInterior wellFormed)
    ≡ realizedLeft (Local.ruleIsConfigured (WF.step wellFormed))
characterInteriorLeftExact wellFormed
    with Local.ruleIsConfigured (WF.step wellFormed)
... | Local.realizes-left = refl
... | Local.realizes-stay = refl
... | Local.realizes-right = refl

characterInteriorRightExact :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Character.rightSymbol (Character.wellFormedStepBeforeInterior wellFormed)
    ≡ realizedRight (Local.ruleIsConfigured (WF.step wellFormed))
characterInteriorRightExact wellFormed
    with Local.ruleIsConfigured (WF.step wellFormed)
... | Local.realizes-left = refl
... | Local.realizes-stay = refl
... | Local.realizes-right = refl

characterInteriorStateExact :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Character.headState (Character.wellFormedStepBeforeInterior wellFormed)
    ≡ realizedSource (Local.ruleIsConfigured (WF.step wellFormed))
characterInteriorStateExact wellFormed
    with Local.ruleIsConfigured (WF.step wellFormed)
... | Local.realizes-left = refl
... | Local.realizes-stay = refl
... | Local.realizes-right = refl

realizedWrite :
  ∀ {machine rule window} →
  Local.RuleRealizesWindow machine rule window →
  Local.Symbol machine
realizedWrite {rule = rule} _ = Local.writeSymbol rule

ruleRealizesProofIrrelevance :
  ∀ {machine rule window}
    (left right : Local.RuleRealizesWindow machine rule window) →
  left ≡ right
ruleRealizesProofIrrelevance
    (Local.realizes-left) (Local.realizes-left) = refl
ruleRealizesProofIrrelevance
    (Local.realizes-stay) (Local.realizes-stay) = refl
ruleRealizesProofIrrelevance
    (Local.realizes-right) (Local.realizes-right) = refl

realizedAfterTail :
  ∀ {machine rule window} →
  Local.RuleRealizesWindow machine rule window →
  List (Local.TapeCell (Local.State machine) (Local.Symbol machine)) →
  List (Local.TapeCell (Local.State machine) (Local.Symbol machine))
realizedAfterTail
    (Local.realizes-left
      {q' = target} {b = write} {leftSymbol = left} {rightSymbol = right})
    suffix =
  Local.headed target left ∷ Local.plain write ∷ Local.plain right ∷ suffix
realizedAfterTail
    (Local.realizes-stay
      {q' = target} {b = write} {leftSymbol = left} {rightSymbol = right})
    suffix =
  Local.plain left ∷ Local.headed target write ∷ Local.plain right ∷ suffix
realizedAfterTail
    (Local.realizes-right
      {q' = target} {b = write} {leftSymbol = left} {rightSymbol = right})
    suffix =
  Local.plain left ∷ Local.plain write ∷ Local.headed target right ∷ suffix

realizedAfterUnique :
  ∀ {machine rule window}
    {prefix suffix : List
      (Local.TapeCell (Local.State machine) (Local.Symbol machine))} →
  WF.PlainCells prefix →
  WF.PlainCells suffix →
  (configured : Local.RuleRealizesWindow machine rule window) →
  WF.ExactlyOneHead
    (Local.append prefix (realizedAfterTail configured suffix))
realizedAfterUnique prefixPlain suffixPlain
    (Local.realizes-left) =
  WF.prependPlain prefixPlain
    (WF.headHere (WF.plainCons (WF.plainCons suffixPlain)))
realizedAfterUnique prefixPlain suffixPlain
    (Local.realizes-stay) =
  WF.prependPlain prefixPlain
    (WF.plainBefore (WF.headHere (WF.plainCons suffixPlain)))
realizedAfterUnique prefixPlain suffixPlain
    (Local.realizes-right) =
  WF.prependPlain prefixPlain
    (WF.plainBefore (WF.plainBefore (WF.headHere suffixPlain)))

characterInteriorAfterTailExact :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Local.newLeft (Local.window (WF.step wellFormed))
    ∷ Local.newCenter (Local.window (WF.step wellFormed))
    ∷ Local.newRight (Local.window (WF.step wellFormed))
    ∷ Local.suffix (WF.occurrence (WF.wellFormedOccurrence wellFormed))
  ≡ realizedAfterTail
      (Local.ruleIsConfigured (WF.step wellFormed))
      (Character.suffix (Character.wellFormedStepBeforeInterior wellFormed))
characterInteriorAfterTailExact wellFormed
    with Local.ruleIsConfigured (WF.step wellFormed)
... | Local.realizes-left
    rewrite ruleRealizesProofIrrelevance
      Local.realizes-left
      (Local.ruleIsConfigured (WF.step wellFormed)) =
  refl
... | Local.realizes-stay
    rewrite ruleRealizesProofIrrelevance
      Local.realizes-stay
      (Local.ruleIsConfigured (WF.step wellFormed)) =
  refl
... | Local.realizes-right
    rewrite ruleRealizesProofIrrelevance
      Local.realizes-right
      (Local.ruleIsConfigured (WF.step wellFormed)) =
  refl

realizedAfterTailLeftNormal :
  ∀ {machine q q' a b left right}
    (configured : Local.RuleRealizesWindow machine
      (Local.tape-rule q a q' b Local.moveLeft)
      (Local.six-cell-window
        (Local.plain left) (Local.headed q a) (Local.plain right)
        (Local.headed q' left) (Local.plain b) (Local.plain right))) →
  ∀ suffix →
  realizedAfterTail configured suffix
  ≡ Local.headed q' left ∷ Local.plain b ∷ Local.plain right ∷ suffix
realizedAfterTailLeftNormal (Local.realizes-left) suffix = refl

realizedAfterTailStayNormal :
  ∀ {machine q q' a b left right}
    (configured : Local.RuleRealizesWindow machine
      (Local.tape-rule q a q' b Local.stayPut)
      (Local.six-cell-window
        (Local.plain left) (Local.headed q a) (Local.plain right)
        (Local.plain left) (Local.headed q' b) (Local.plain right))) →
  ∀ suffix →
  realizedAfterTail configured suffix
  ≡ Local.plain left ∷ Local.headed q' b ∷ Local.plain right ∷ suffix
realizedAfterTailStayNormal (Local.realizes-stay) suffix = refl

realizedAfterTailRightNormal :
  ∀ {machine q q' a b left right}
    (configured : Local.RuleRealizesWindow machine
      (Local.tape-rule q a q' b Local.moveRight)
      (Local.six-cell-window
        (Local.plain left) (Local.headed q a) (Local.plain right)
        (Local.plain left) (Local.plain b) (Local.headed q' right))) →
  ∀ suffix →
  realizedAfterTail configured suffix
  ≡ Local.plain left ∷ Local.plain b ∷ Local.headed q' right ∷ suffix
realizedAfterTailRightNormal (Local.realizes-right) suffix = refl

canonicalProjectionAfterWellFormedConfigured :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
    (afterUnique : WF.ExactlyOneHead (Local.cells after)) →
    Local.RuleRealizesWindow machine
      (Local.rule (WF.step wellFormed))
      (Local.window (WF.step wellFormed)) →
  Canonical.canonicalProjection afterUnique
    ≡ OneStep.standardAfterOfRule
        (Character.wellFormedStepBeforeInterior wellFormed)
        (Local.rule (WF.step wellFormed))

canonicalProjectionAfterWellFormed :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Canonical.canonicalProjection (WF.afterExactlyOneHead wellFormed)
    ≡ OneStep.standardAfterOfRule
        (Character.wellFormedStepBeforeInterior wellFormed)
        (Local.rule (WF.step wellFormed))
canonicalProjectionAfterWellFormed wellFormed =
  canonicalProjectionAfterWellFormedConfigured
    wellFormed (WF.afterExactlyOneHead wellFormed)
    (Local.ruleIsConfigured (WF.step wellFormed))

canonicalProjectionAfterWellFormedConfigured-byWitness :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
    (afterUnique : WF.ExactlyOneHead (Local.cells after)) →
    Local.RuleRealizesWindow machine
      (Local.rule (WF.step wellFormed))
      (Local.window (WF.step wellFormed)) →
  Canonical.canonicalProjection afterUnique
    ≡ OneStep.standardAfterOfRule
        (Character.wellFormedStepBeforeInterior wellFormed)
        (Local.rule (WF.step wellFormed))

canonicalProjectionAfterWellFormedConfigured-byWitness {machine = machine}
    wellFormed afterUnique
    (Local.realizes-left
      {q = q} {q' = target} {a = read} {b = write}
      {leftSymbol = left} {rightSymbol = right})
    =
  let expectedTailEq =
        realizedAfterTailLeftNormal
          (Local.ruleIsConfigured (WF.step wellFormed))
          (Character.suffix
            (Character.wellFormedStepBeforeInterior wellFormed))
      rawShapeUnique :
        WF.ExactlyOneHead
          (Local.append
            (Character.prefix
              (Character.wellFormedStepBeforeInterior wellFormed))
            (Local.headed target left
              ∷ Local.plain write
              ∷ Local.plain right
              ∷ Character.suffix
                  (Character.wellFormedStepBeforeInterior wellFormed)))
      rawShapeUnique =
        WF.prependPlain
          (Character.prefixPlain
            (Character.wellFormedStepBeforeInterior wellFormed))
          (WF.headHere
            {state = target} {symbol = left}
            (WF.plainCons
              {symbol = write}
              (WF.plainCons
                {symbol = right}
                (Character.suffixPlain
                  (Character.wellFormedStepBeforeInterior wellFormed)))))
      expectedUnique = rawShapeUnique
      expectedShapeEq =
        trans
          (Local.afterShape
            (WF.occurrence (WF.wellFormedOccurrence wellFormed)))
          (cong₂ Local.append
            (sym (characterInteriorPrefixExact wellFormed))
            (trans
              (characterInteriorAfterTailExact wellFormed)
              expectedTailEq))
      transportedUnique =
        WF.transportExactlyOneHead
          (sym expectedShapeEq)
          expectedUnique
  in trans
      (Canonical.canonicalProjectionCells-unique
        afterUnique transportedUnique)
      (trans
        (Canonical.canonicalProjection_transport
          expectedShapeEq
          transportedUnique expectedUnique)
        (trans
          (canonicalAfterLeftShape
            {left = Character.leftSymbol
              (Character.wellFormedStepBeforeInterior wellFormed)}
            {right = Character.rightSymbol
              (Character.wellFormedStepBeforeInterior wellFormed)}
            {write = write} {target = target}
            (Character.prefixPlain
              (Character.wellFormedStepBeforeInterior wellFormed))
            (Character.suffixPlain
              (Character.wellFormedStepBeforeInterior wellFormed)))
          (cong₂
            (λ prefixSymbols suffixSymbols →
              Standard.standard-configuration
                prefixSymbols target
                (Character.leftSymbol
                  (Character.wellFormedStepBeforeInterior wellFormed))
                (write ∷ Character.rightSymbol
                  (Character.wellFormedStepBeforeInterior wellFormed) ∷
                  suffixSymbols))
            refl
            refl)))
canonicalProjectionAfterWellFormedConfigured-byWitness wellFormed afterUnique
    (Local.realizes-stay
      {q = q} {q' = target} {a = read} {b = write}
      {leftSymbol = left} {rightSymbol = right})
    =
  let interior = Character.wellFormedStepBeforeInterior wellFormed
      expectedUnique =
        WF.prependPlain
          (WF.prefixPlain (WF.wellFormedOccurrence wellFormed))
          (WF.plainBefore
            (WF.headHere
              (WF.plainCons
                (WF.suffixPlain (WF.wellFormedOccurrence wellFormed)))))
      expectedShapeEq =
        Local.afterShape
          (WF.occurrence (WF.wellFormedOccurrence wellFormed))
      transportedUnique =
        WF.transportExactlyOneHead
          (sym expectedShapeEq)
          expectedUnique
      farLeftEq =
        sym
          (farLeftSymbols-transport
            (characterInteriorPrefixExact wellFormed)
            (Character.prefixPlain interior)
            (WF.prefixPlain (WF.wellFormedOccurrence wellFormed)))
      suffixSymbolsEq =
        sym
          (plainSymbols-transport
            (characterInteriorSuffixExact wellFormed)
            (Character.suffixPlain interior)
            (WF.suffixPlain (WF.wellFormedOccurrence wellFormed)))
      leftEq : Character.leftSymbol interior ≡ left
      leftEq =
        trans
          (characterInteriorLeftExact wellFormed)
          (trans
            (cong realizedLeft
              (ruleRealizesProofIrrelevance
                (Local.ruleIsConfigured (WF.step wellFormed))
                Local.realizes-stay))
            refl)
      rightEq : Character.rightSymbol interior ≡ right
      rightEq =
        trans
          (characterInteriorRightExact wellFormed)
          (trans
            (cong realizedRight
              (ruleRealizesProofIrrelevance
                (Local.ruleIsConfigured (WF.step wellFormed))
                Local.realizes-stay))
            refl)
  in trans
      (Canonical.canonicalProjectionCells-unique
        afterUnique transportedUnique)
      (trans
        (Canonical.canonicalProjection_transport
          expectedShapeEq transportedUnique expectedUnique)
        (trans
          (canonicalAfterStayShape
            {left = Character.leftSymbol
              (Character.wellFormedStepBeforeInterior wellFormed)}
            {right = Character.rightSymbol
              (Character.wellFormedStepBeforeInterior wellFormed)}
            {write = write} {target = target}
            (WF.prefixPlain (WF.wellFormedOccurrence wellFormed))
            (WF.suffixPlain (WF.wellFormedOccurrence wellFormed)))
          (cong₄
            (λ leftSymbol prefixSymbols rightSymbol suffixSymbols →
              Standard.standard-configuration
                (leftSymbol ∷ prefixSymbols)
                target write
                (rightSymbol ∷ suffixSymbols))
            refl
            farLeftEq
            refl
            suffixSymbolsEq)))
canonicalProjectionAfterWellFormedConfigured-byWitness {machine = machine}
    wellFormed afterUnique
    (Local.realizes-right
      {q = q} {q' = target} {a = read} {b = write}
      {leftSymbol = left} {rightSymbol = right}) =
  let expectedUnique =
        WF.prependPlain
          (WF.prefixPlain (WF.wellFormedOccurrence wellFormed))
          (WF.plainBefore
            (WF.plainBefore
              (WF.headHere
                (WF.suffixPlain (WF.wellFormedOccurrence wellFormed)))))
      transportedUnique =
        WF.transportExactlyOneHead
          (sym (Local.afterShape
            (WF.occurrence (WF.wellFormedOccurrence wellFormed))))
          expectedUnique
      interior = Character.wellFormedStepBeforeInterior wellFormed
      leftEq : left ≡ Character.leftSymbol interior
      leftEq =
        trans
          (sym
            (realizedLeft-right-normal
              (Local.ruleIsConfigured (WF.step wellFormed))))
          (sym (characterInteriorLeftExact wellFormed))
      rightEq : right ≡ Character.rightSymbol interior
      rightEq =
        trans
          (sym
            (realizedRight-right-normal
              (Local.ruleIsConfigured (WF.step wellFormed))))
          (sym (characterInteriorRightExact wellFormed))
      farLeftEq =
        farLeftSymbols-transport
          (sym (characterInteriorPrefixExact wellFormed))
          (WF.prefixPlain (WF.wellFormedOccurrence wellFormed))
          (Character.prefixPlain interior)
      suffixSymbolsEq =
        plainSymbols-transport
          (sym (characterInteriorSuffixExact wellFormed))
          (WF.suffixPlain (WF.wellFormedOccurrence wellFormed))
          (Character.suffixPlain interior)
  in trans
      (Canonical.canonicalProjectionCells-unique
        afterUnique transportedUnique)
      (trans
        (Canonical.canonicalProjection_transport
          (Local.afterShape
            (WF.occurrence (WF.wellFormedOccurrence wellFormed)))
          transportedUnique expectedUnique)
        (trans
          (canonicalAfterRightShape
            {left = left} {right = right} {write = write} {target = target}
            (WF.prefixPlain (WF.wellFormedOccurrence wellFormed))
            (WF.suffixPlain (WF.wellFormedOccurrence wellFormed)))
          (rightStandardConfigTransport
            {standardMachine = Standard.standardControlOfConcrete machine}
            {left = left}
            {left' = Character.leftSymbol interior}
            {right = right}
            {right' = Character.rightSymbol interior}
            {write = write}
            {target = target}
            {prefix = OneStep.farLeftSymbols
              (WF.prefixPlain (WF.wellFormedOccurrence wellFormed))}
            {prefix' = OneStep.farLeftSymbols
              (Character.prefixPlain interior)}
            {suffix = OneStep.plainSymbols
              (WF.suffixPlain (WF.wellFormedOccurrence wellFormed))}
            {suffix' = OneStep.plainSymbols
              (Character.suffixPlain interior)}
            leftEq farLeftEq rightEq suffixSymbolsEq)))

canonicalProjectionAfterWellFormedConfigured wellFormed afterUnique configured =
  canonicalProjectionAfterWellFormedConfigured-byWitness
    wellFormed afterUnique configured

-- Canonical projection of the actual before-row agrees with the intrinsic
-- one-step owner.
canonicalProjectionBeforeWellFormed :
  ∀ {machine before after}
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Canonical.canonicalProjection (WF.beforeExactlyOneHead wellFormed)
    ≡ OneStep.standardBeforeOfInterior
        (Character.wellFormedStepBeforeInterior wellFormed)
canonicalProjectionBeforeWellFormed wellFormed =
  trans
    (Canonical.canonicalProjectionCells-unique
      (WF.beforeExactlyOneHead wellFormed)
      (Character.interiorHeadIsUnique
        (Character.wellFormedStepBeforeInterior wellFormed)))
    (canonicalProjectionOfInterior
      (Character.wellFormedStepBeforeInterior wellFormed))

------------------------------------------------------------------------
-- Exact canonical one-step theorem.
------------------------------------------------------------------------

canonicalWellFormedStepProjectsToStandard :
  ∀ {machine before after}
    (deterministic : Determinism.RuleKeyDeterministic machine)
    (wellFormed : WF.WellFormedMachineStep machine before after) →
  Standard.standardNext
      (Standard.standardControlOfConcrete machine)
      (Canonical.canonicalProjection (WF.beforeExactlyOneHead wellFormed))
    ≡ just
      (Canonical.canonicalProjection (WF.afterExactlyOneHead wellFormed))
canonicalWellFormedStepProjectsToStandard deterministic wellFormed =
  trans
    (cong
      (Standard.standardNext
        (Standard.standardControlOfConcrete _))
      (canonicalProjectionBeforeWellFormed wellFormed))
    (trans
      (OneStep.wellFormedConcreteStepProjectsToStandardStep
        deterministic wellFormed)
      (cong just (sym (canonicalProjectionAfterWellFormed wellFormed))))

-- Proof witnesses for uniqueness do not affect the observable one-step
-- statement, so callers may use any ExactlyOneHead proofs for the same rows.
canonicalWellFormedStepProjectsToStandardAnyProof :
  ∀ {machine before after}
    (deterministic : Determinism.RuleKeyDeterministic machine)
    (wellFormed : WF.WellFormedMachineStep machine before after)
    (beforeUnique : WF.ExactlyOneHead (Local.cells before))
    (afterUnique : WF.ExactlyOneHead (Local.cells after)) →
  Standard.standardNext
      (Standard.standardControlOfConcrete machine)
      (Canonical.canonicalProjection beforeUnique)
    ≡ just (Canonical.canonicalProjection afterUnique)
canonicalWellFormedStepProjectsToStandardAnyProof
    deterministic wellFormed beforeUnique afterUnique
  = trans
      (cong
        (Standard.standardNext
          (Standard.standardControlOfConcrete _))
        (Canonical.canonicalProjectionCells-unique
          beforeUnique (WF.beforeExactlyOneHead wellFormed)))
      (trans
        (canonicalWellFormedStepProjectsToStandard deterministic wellFormed)
        (cong just
          (sym
            (Canonical.canonicalProjectionCells-unique
              afterUnique (WF.afterExactlyOneHead wellFormed)))))

------------------------------------------------------------------------
-- MAX-CUT STATUS
--
-- PAID HERE (subject to exact-head Agda certification):
-- * canonical ExactlyOneHead projection = intrinsic interior projection;
-- * canonical actual after-row = the directional standard after-state;
-- * every deterministic WellFormedMachineStep becomes one exact standardNext;
-- * theorem is independent of the chosen uniqueness proofs.
--
-- NEXT:
-- * induction over the existing WellFormedTapeRun;
-- * exact run-length/acceptance preservation;
-- * polynomial clock translation and infrastructure freeze.
------------------------------------------------------------------------
