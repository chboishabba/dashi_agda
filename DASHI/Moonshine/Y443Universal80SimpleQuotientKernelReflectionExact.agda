module DASHI.Moonshine.Y443Universal80SimpleQuotientKernelReflectionExact where

------------------------------------------------------------------------
-- SOURCE-EXACT NONABELIAN KERNEL REFLECTION FROM SIMPLE 80 QUOTIENT.
--
-- This replaces the infeasible plan to enumerate every equality in the
-- original selected G with the ordinary simple-group kernel argument.
--
-- The mathematical input is the ORIGINAL Ivanov/Bray theorem that the
-- true 80-relator quotient is the Monster, plus Monster simplicity;
-- NOT a generic assumption that the selected group has no extra
-- relations. Their honest source interpretation remains outstanding.
--
-- One selected generator must act nontrivially, and actual node words
-- must cover G for the resulting selected-group isomorphism.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (true)
import DASHI.Moonshine.Y443AllCoxeterGraphLawsFrom80Exact as Graph
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
import DASHI.Moonshine.Y443Universal80RelatorCongruenceExact as U
import DASHI.Moonshine.Y443PresentedGroupNodeGenerationExact as Presented
import DASHI.Moonshine.Y443VNaturalPairGenerationExact as Pair
import DASHI.Moonshine.Y443CoxeterPresentationExact as Y
import DASHI.Moonshine.Y443JMDPowerFiveSixAlgebraExact as Algebra
import DASHI.Moonshine.TwistedModuleModularity as TM
import DASHI.Moonshine.Y443TwoGeneratorSameVOAActionExact as Actions
import DASHI.Moonshine.Y443JMDPresentedVNaturalCapstoneExact as JMD
import DASHI.Moonshine.VertexOperatorAlgebraCore as VOA
import DASHI.Moonshine.VNaturalOrbifoldConstruction as VN
import DASHI.Moonshine.Y443JMDTracePowerExact as Trace
import DASHI.Moonshine.Y443JMDConcretePairPowerCompilerExact as Compiler
import DASHI.Moonshine.Y443JMDFromRelatorsToPowerExact as JMDRelators
import DASHI.Moonshine.Y443JMDSourceWordInstantiationExact as JMDWords

_≢_ : ∀ {A : Set} → A → A → Set
x ≢ y = x ≡ y → ⊥

-- For the universal *actual* 80-relator setoid group, normal subgroup
-- simplicity is equivalently a dichotomy for GROUP CONGRUENCES containing
-- the original 80 relations. This is NOT a statement of the C2 parity
-- theorem: perfectness alone does not imply this dichotomy.
record Original80SimpleCongruenceAuthority : Set₂ where
  field
    everyGroupCongruenceIsTrivialOrTotal :
      (C : U.AdmissibleCongruence) →
      ((∀ {x y} → U.R C x y → U._≈₈₀_ x y)
       ⊎
       (∀ x y → U.R C x y))
open Original80SimpleCongruenceAuthority public

module Selected
    {G : Set}
    (gi : TM.GroupWithInverse G)
    (nodes : Y.Node → G)
    (originalRelators :
      Pair.RelatorsSatisfied gi nodes Y.monsterRelators) where

  module I = U.Interpretation gi nodes originalRelators
  module A = Algebra.PowerAlgebra gi

  -- The actual selected word-evaluation kernel is an admissible
  -- congruence because original group operations are genuine and all
  -- original 80 relators hold under the selected node interpretation.
  originalSelectedKernel : U.AdmissibleCongruence
  originalSelectedKernel = record
    { U.AdmissibleCongruence.R =
        λ x y → I.eval x ≡ I.eval y
    ; U.AdmissibleCongruence.rRefl = λ x → refl
    ; U.AdmissibleCongruence.rSym = Algebra.sym
    ; U.AdmissibleCongruence.rTrans = Algebra.trans
    ; U.AdmissibleCongruence.rMul =
        Algebra.cong₂ (Pair.multiply gi)
    ; U.AdmissibleCongruence.rInv =
        Algebra.cong (Pair.inverse gi)
    ; U.AdmissibleCongruence.rAssoc =
        λ x y z → A.assoc (I.eval x) (I.eval y) (I.eval z)
    ; U.AdmissibleCongruence.rLeftId =
        λ x → A.leftId (I.eval x)
    ; U.AdmissibleCongruence.rRightId =
        λ x → A.rightId (I.eval x)
    ; U.AdmissibleCongruence.rLeftInverse =
        λ x → TM.GroupWithInverse.leftInverse gi (I.eval x)
    ; U.AdmissibleCongruence.rRightInverse =
        λ x → TM.GroupWithInverse.rightInverse gi (I.eval x)
    ; U.AdmissibleCongruence.rSourceRelator =
        λ w member → I.sound (U.sourceRelator w member)
    }

  -- A concrete selected node that is NOT the identity suffices.
  -- No all-elements kernel reflection premise is used.
  record ActualSelectedNontrivialNode : Set where
    field
      witnessNode : Y.Node
      witnessNonidentity :
        nodes witnessNode ≢ Pair.identity gi
  open ActualSelectedNontrivialNode public

  -- A single MOVED STATE of the actual typed selected group action
  -- proves the original witness is not the identity. This is much
  -- weaker than assuming faithful action or an all-word isomorphism.
  nonidentityNodeFromMovingState :
    ∀ {S : Set} →
    (action : Actions.ActualGroupAction {G} {S} gi) →
    (n : Y.Node) (state : S) →
    Actions.act action (nodes n) state ≢ state →
    ActualSelectedNontrivialNode
  nonidentityNodeFromMovingState action n state moves = record
    { witnessNode = n
    ; witnessNonidentity = λ eq →
        moves (Algebra.trans
          (Algebra.cong (λ g → Actions.act action g state) eq)
          (Actions.actsIdentity action state))
    }


  -- SECOND source-native M2 nontriviality path, exploiting the actual
  -- JMD w=x4*beta relation and x4=w^5. This avoids requiring
  -- original Griess weight-two matrices when a genuine selected
  -- order-ten trace certificate already establishes w^5 != identity.
  originalW : G
  originalW = JMDWords.wElement gi nodes

  jmdW5NonidentityProvesX4Nonidentity :
    (powers : Compiler.JMDConcretePowers gi nodes) →
    Trace.groupPower gi originalW 5 ≢ Pair.identity gi →
    ActualSelectedNontrivialNode
  jmdW5NonidentityProvesX4Nonidentity powers w5Nonid = record
    { witnessNode = JMDWords.x4
    ; witnessNonidentity = λ x4IsIdentity →
        w5Nonid
          (Algebra.trans
            (Algebra.sym (Compiler.sourceX4Fifth powers))
            x4IsIdentity)
    }

  -- The ORIGINAL 80 relators supply the x4-square and all x4-beta
  -- commutations. The remaining original path-source theorem is
  -- beta^5=identity. It is consumed from the existing JMD owner,
  -- not made into a new arbitrary fifth-power compiler.
  originalJMDW5NonidentityFromRelators :
    (betaOrderFive : JMDRelators.JMDBetaOrderFive gi nodes) →
    Trace.groupPower gi originalW 5 ≢ Pair.identity gi →
    ActualSelectedNontrivialNode
  originalJMDW5NonidentityFromRelators betaOrderFive w5Nonid =
    jmdW5NonidentityProvesX4Nonidentity
      (JMDRelators.powerFromActualEightyRelators gi nodes
        originalRelators betaOrderFive)
      w5Nonid

  simpleQuotientAndOneNonidentityNodeReflectsAllWords :
    Original80SimpleCongruenceAuthority →
    ActualSelectedNontrivialNode →
    ∀ x y → I.eval x ≡ I.eval y → U._≈₈₀_ x y
  simpleQuotientAndOneNonidentityNodeReflectsAllWords
    simple selected x y eq
    with everyGroupCongruenceIsTrivialOrTotal simple originalSelectedKernel
  ... | inj₁ minimal = minimal eq
  ... | inj₂ total =
    absurd (witnessNonidentity selected
      (total (Presented.generator (witnessNode selected))
             Presented.empty))
    where
    absurd : ⊥ → U._≈₈₀_ x y
    absurd ()

  actualKernelReflectionFromPublishedSimplicity :
    Original80SimpleCongruenceAuthority →
    ActualSelectedNontrivialNode →
    I.NoExtraSelectedRelations
  actualKernelReflectionFromPublishedSimplicity simple selected =
    record
      { I.NoExtraSelectedRelations.reflectsEquality =
          simpleQuotientAndOneNonidentityNodeReflectsAllWords
            simple selected
      }



  -- A nontrivial selected group need not supply a designated moved node
  -- or a fifth-power certificate. Connected Coxeter graph forces collapse
  -- of every node if any single node is identity.
  module GraphLaws = Graph.Source gi nodes originalRelators

  identityPropagatesAcrossEdge :
    (x y : Y.Node) → Y.adjacent x y ≡ true →
    nodes x ≡ A.e → nodes y ≡ A.e
  identityPropagatesAcrossEdge x y adjacent xId =
    Algebra.trans
      (Algebra.sym
        (Algebra.trans
          (Algebra.cong₂ A.mul xId
            (Algebra.cong (A.mul (nodes y)) xId))
          (Algebra.trans (A.leftId (A.mul (nodes y) A.e))
            (A.rightId (nodes y)))))
      (Algebra.trans
        (GraphLaws.braidAdjacent x y adjacent)
        (Algebra.trans
          (Algebra.cong (A.mul (nodes y))
            (Algebra.cong (λ z → A.mul z (nodes y)) xId))
          (Algebra.trans
            (Algebra.cong (A.mul (nodes y)) (A.leftId (nodes y)))
            (GraphLaws.squareOriginal y))))

  identityAtRoot :
    (n : Y.Node) → nodes n ≡ A.e → nodes Y.a ≡ A.e
  identityAtRoot Y.a p = p
  identityAtRoot Y.b1 p = (identityPropagatesAcrossEdge Y.b1 Y.a refl p)
  identityAtRoot Y.c1 p = (identityPropagatesAcrossEdge Y.b1 Y.a refl (identityPropagatesAcrossEdge Y.c1 Y.b1 refl p))
  identityAtRoot Y.d1 p = (identityPropagatesAcrossEdge Y.b1 Y.a refl (identityPropagatesAcrossEdge Y.c1 Y.b1 refl (identityPropagatesAcrossEdge Y.d1 Y.c1 refl p)))
  identityAtRoot Y.e1 p = (identityPropagatesAcrossEdge Y.b1 Y.a refl (identityPropagatesAcrossEdge Y.c1 Y.b1 refl (identityPropagatesAcrossEdge Y.d1 Y.c1 refl (identityPropagatesAcrossEdge Y.e1 Y.d1 refl p))))
  identityAtRoot Y.b2 p = (identityPropagatesAcrossEdge Y.b2 Y.a refl p)
  identityAtRoot Y.c2 p = (identityPropagatesAcrossEdge Y.b2 Y.a refl (identityPropagatesAcrossEdge Y.c2 Y.b2 refl p))
  identityAtRoot Y.d2 p = (identityPropagatesAcrossEdge Y.b2 Y.a refl (identityPropagatesAcrossEdge Y.c2 Y.b2 refl (identityPropagatesAcrossEdge Y.d2 Y.c2 refl p)))
  identityAtRoot Y.e2 p = (identityPropagatesAcrossEdge Y.b2 Y.a refl (identityPropagatesAcrossEdge Y.c2 Y.b2 refl (identityPropagatesAcrossEdge Y.d2 Y.c2 refl (identityPropagatesAcrossEdge Y.e2 Y.d2 refl p))))
  identityAtRoot Y.b3 p = (identityPropagatesAcrossEdge Y.b3 Y.a refl p)
  identityAtRoot Y.c3 p = (identityPropagatesAcrossEdge Y.b3 Y.a refl (identityPropagatesAcrossEdge Y.c3 Y.b3 refl p))
  identityAtRoot Y.d3 p = (identityPropagatesAcrossEdge Y.b3 Y.a refl (identityPropagatesAcrossEdge Y.c3 Y.b3 refl (identityPropagatesAcrossEdge Y.d3 Y.c3 refl p)))

  identityFromRoot :
    nodes Y.a ≡ A.e → (n : Y.Node) → nodes n ≡ A.e
  identityFromRoot p Y.a = p
  identityFromRoot p Y.b1 = (identityPropagatesAcrossEdge Y.a Y.b1 refl p)
  identityFromRoot p Y.c1 = (identityPropagatesAcrossEdge Y.b1 Y.c1 refl (identityPropagatesAcrossEdge Y.a Y.b1 refl p))
  identityFromRoot p Y.d1 = (identityPropagatesAcrossEdge Y.c1 Y.d1 refl (identityPropagatesAcrossEdge Y.b1 Y.c1 refl (identityPropagatesAcrossEdge Y.a Y.b1 refl p)))
  identityFromRoot p Y.e1 = (identityPropagatesAcrossEdge Y.d1 Y.e1 refl (identityPropagatesAcrossEdge Y.c1 Y.d1 refl (identityPropagatesAcrossEdge Y.b1 Y.c1 refl (identityPropagatesAcrossEdge Y.a Y.b1 refl p))))
  identityFromRoot p Y.b2 = (identityPropagatesAcrossEdge Y.a Y.b2 refl p)
  identityFromRoot p Y.c2 = (identityPropagatesAcrossEdge Y.b2 Y.c2 refl (identityPropagatesAcrossEdge Y.a Y.b2 refl p))
  identityFromRoot p Y.d2 = (identityPropagatesAcrossEdge Y.c2 Y.d2 refl (identityPropagatesAcrossEdge Y.b2 Y.c2 refl (identityPropagatesAcrossEdge Y.a Y.b2 refl p)))
  identityFromRoot p Y.e2 = (identityPropagatesAcrossEdge Y.d2 Y.e2 refl (identityPropagatesAcrossEdge Y.c2 Y.d2 refl (identityPropagatesAcrossEdge Y.b2 Y.c2 refl (identityPropagatesAcrossEdge Y.a Y.b2 refl p))))
  identityFromRoot p Y.b3 = (identityPropagatesAcrossEdge Y.a Y.b3 refl p)
  identityFromRoot p Y.c3 = (identityPropagatesAcrossEdge Y.b3 Y.c3 refl (identityPropagatesAcrossEdge Y.a Y.b3 refl p))
  identityFromRoot p Y.d3 = (identityPropagatesAcrossEdge Y.c3 Y.d3 refl (identityPropagatesAcrossEdge Y.b3 Y.c3 refl (identityPropagatesAcrossEdge Y.a Y.b3 refl p)))

  inverseIdentity : A.inv A.e ≡ A.e
  inverseIdentity = Algebra.sym
    (GraphLaws.R.leftInverseUnique A.e A.e (A.leftId A.e))

  allGroupCollapsesFromOneNode :
    Presented.PresentedByY443Nodes gi nodes →
    (n : Y.Node) → nodes n ≡ A.e → (g : G) → g ≡ A.e
  allGroupCollapsesFromOneNode presented n p g =
    Pair.allFromNodes
      (Presented.nodeGenerationFromPresentedSyntax gi nodes presented)
      (λ z → z ≡ A.e)
      refl
      (λ px py → Algebra.trans (Algebra.cong₂ A.mul px py) (A.leftId A.e))
      (λ px → Algebra.trans (Algebra.cong A.inv px) inverseIdentity)
      (identityFromRoot (identityAtRoot n p)) g

  everyNodeNonidentityFromGroupWitness :
    Presented.PresentedByY443Nodes gi nodes →
    (g : G) → g ≢ A.e → (n : Y.Node) → nodes n ≢ A.e
  everyNodeNonidentityFromGroupWitness presented g nontrivial n p =
    nontrivial (allGroupCollapsesFromOneNode presented n p g)

  nontrivialNodeFromAnyGroupWitness :
    Presented.PresentedByY443Nodes gi nodes →
    (g : G) → g ≢ A.e → ActualSelectedNontrivialNode
  nontrivialNodeFromAnyGroupWitness presented g nontrivial = record
    { witnessNode = Y.a
    ; witnessNonidentity =
        everyNodeNonidentityFromGroupWitness presented g nontrivial Y.a
    }

  kernelReflectionFromAnyGroupWitness :
    Original80SimpleCongruenceAuthority →
    Presented.PresentedByY443Nodes gi nodes →
    (g : G) → g ≢ A.e →
    I.NoExtraSelectedRelations
  kernelReflectionFromAnyGroupWitness simple presented g nontrivial =
    actualKernelReflectionFromPublishedSimplicity simple
      (nontrivialNodeFromAnyGroupWitness presented g nontrivial)

  -- The subgroup/image actually generated by the 12 selected nodes can
  -- be defined as a setoid group on original words, modulo equality
  -- of their selected evaluations. No surjectivity onto all G required.
  selectedImageSetoidGroup : U.SetoidGroup
  selectedImageSetoidGroup = record
    { U.SetoidGroup.Carrier = U.Expr
    ; U.SetoidGroup.Equivalent = U.R originalSelectedKernel
    ; U.SetoidGroup.unit = Presented.empty
    ; U.SetoidGroup.product = Presented.multiply
    ; U.SetoidGroup.inverse = Presented.inverse
    ; U.SetoidGroup.reflexive =
        U.rRefl originalSelectedKernel
    ; U.SetoidGroup.symmetric =
        U.rSym originalSelectedKernel
    ; U.SetoidGroup.transitive =
        U.rTrans originalSelectedKernel
    ; U.SetoidGroup.productCongruent =
        U.rMul originalSelectedKernel
    ; U.SetoidGroup.inverseCongruent =
        U.rInv originalSelectedKernel
    ; U.SetoidGroup.associative =
        U.rAssoc originalSelectedKernel
    ; U.SetoidGroup.leftUnit =
        U.rLeftId originalSelectedKernel
    ; U.SetoidGroup.rightUnit =
        U.rRightId originalSelectedKernel
    ; U.SetoidGroup.leftInverse =
        U.rLeftInverse originalSelectedKernel
    ; U.SetoidGroup.rightInverse =
        U.rRightInverse originalSelectedKernel
    }

  -- The selected-image word relation is *exactly* the original
  -- 80-relator quotient relation once the published simple quotient
  -- and one nonidentity selected image are supplied. In particular,
  -- selected-word generation of ALL of G is not necessary here.
  simpleSourceIdentifiesOriginalAndImageSetoids :
    Original80SimpleCongruenceAuthority →
    ActualSelectedNontrivialNode →
    (x y : U.Expr) →
    (U._≈₈₀_ x y → U.R originalSelectedKernel x y)
      ×
    (U.R originalSelectedKernel x y → U._≈₈₀_ x y)
  simpleSourceIdentifiesOriginalAndImageSetoids simple selected x y =
    (λ p → I.sound p) ,
    (simpleQuotientAndOneNonidentityNodeReflectsAllWords simple selected x y)

  module WithOriginalSources
    (simple : Original80SimpleCongruenceAuthority)
    (selected : ActualSelectedNontrivialNode)
    (generated : Presented.PresentedByY443Nodes gi nodes) where

    selectedKernel : I.NoExtraSelectedRelations
    selectedKernel = actualKernelReflectionFromPublishedSimplicity
      simple selected

    module Iso = I.SelectedEquivalence generated selectedKernel

    -- The actual original selected group is now equivalent, in the
    -- correct setoid-group sense, to the universal 80-relator quotient.
    selectedToAfterFrom :
      (g : G) → I.eval (Iso.fromSelected g) ≡ g
    selectedToAfterFrom = Iso.toAfterFrom

    presentedFromAfterTo :
      (w : U.Expr) →
      U._≈₈₀_ (Iso.fromSelected (I.eval w)) w
    presentedFromAfterTo = Iso.fromAfterTo


------------------------------------------------------------------------
-- DIRECT REUSE OF THE EXISTING ORIGINAL SELECTED JMD/VNATURAL OWNER.
-- No parallel choice of G, no independent node map, and no rebuilt
-- signed-word generation source. The three genuinely uninhabited
-- sources (actual JMD selection, historical simplicity, moved state)
-- remain visible.
------------------------------------------------------------------------

module OriginalSelectedJMDSource
    {G : Set}
    (source : JMD.PresentedY443VNaturalSource G) where

  module Real = Selected
    (JMD.groupWithInverse source)
    (JMD.nodes source)
    (JMD.relatorsHold source)


  -- This is THE LITERAL source selected group action on the actual
  -- selected Vnatural carrier. The older VOAGroupAction has only a
  -- Set-valued identity-law field, so we request just the single
  -- genuine identity action equation needed at the moved state.
  SelectedState : Set
  SelectedState =
    VOA.GradedModule.Carrier
      (VOA.VertexOperatorAlgebra.gradedModule
        (VN.VNaturalConstruction.Vnatural (JMD.construction source)))

  literalSelectedAction : G → SelectedState → SelectedState
  literalSelectedAction =
    VOA.VOAGroupAction.act (JMD.action source)

  oneOriginalMovedStateImpliesNontrivialNode :
    (n : Y.Node) (state : SelectedState) →
    literalSelectedAction
      (Pair.identity (JMD.groupWithInverse source)) state ≡ state →
    literalSelectedAction (JMD.nodes source n) state ≢ state →
    Real.ActualSelectedNontrivialNode
  oneOriginalMovedStateImpliesNontrivialNode n state identityAt moves =
    record
      { Real.ActualSelectedNontrivialNode.witnessNode = n
      ; Real.ActualSelectedNontrivialNode.witnessNonidentity =
          λ equality →
            moves (Algebra.trans
              (Algebra.cong
                (λ g → literalSelectedAction g state) equality)
              identityAt)
      }

  module FromHistoricalAndMovedState
    (simple : Original80SimpleCongruenceAuthority)
    (moved : Real.ActualSelectedNontrivialNode) where

    originalKernelReflection : ∀ x y →
      Real.I.eval x ≡ Real.I.eval y → U._≈₈₀_ x y
    originalKernelReflection =
      Real.simpleQuotientAndOneNonidentityNodeReflectsAllWords
        simple moved

    module SameJMD = Real.WithOriginalSources
      simple moved (JMD.presentationSurjective source)

    actualSelectedToAfterFrom :
      (g : G) →
      Real.I.eval (SameJMD.Iso.fromSelected g) ≡ g
    actualSelectedToAfterFrom = SameJMD.selectedToAfterFrom

    actualPresentedFromAfterTo :
      (w : U.Expr) →
      U._≈₈₀_
        (SameJMD.Iso.fromSelected (Real.I.eval w)) w
    actualPresentedFromAfterTo = SameJMD.presentedFromAfterTo
