module DASHI.Interop.ReviewFixturesGenerated where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.String using (String)
import DASHI.Interop.OntoCleanBHFGeometricCorrespondenceExact

data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A

infixr 5 _∷_ _++_

rowLength : {A : Set} → List A → Nat
rowLength [] = zero
rowLength (_ ∷ xs) = suc (rowLength xs)

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

generatedRow : String → String → String → ScopeStatus → String →
  BHFSlot → String → EvidenceBasis → EvidenceBasis → String → String →
  OntoCleanJSONRow
generatedRow item value prop scope reason slot action claimBasis slotBasis receipt statement =
  ontoclean-json-row item value prop scope reason
  emptyJSONProfile emptyJSONProfile annotationRequired claimBasis
  annotationRequired slotBasis receipt statement
  nothing unresolvedStatus nothing slot action proposalOnlyAuthority

review5Row001 : OntoCleanJSONRow
review5Row001 = generatedRow "Q100052791" "Q100052008" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100052791 P279 Q100052008"

review5Row002 : OntoCleanJSONRow
review5Row002 = generatedRow "Q100052562" "Q100052008" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100052562 P279 Q100052008"

review5Row003 : OntoCleanJSONRow
review5Row003 = generatedRow "Q100052791" "Q100052938" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100052791 P279 Q100052938"

review5Row004 : OntoCleanJSONRow
review5Row004 = generatedRow "Q100004761" "Q100095237" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100004761 P279 Q100095237"

review5Row005 : OntoCleanJSONRow
review5Row005 = generatedRow "Q1001103" "Q1001086" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001103 P279 Q1001086"

review5Row006 : OntoCleanJSONRow
review5Row006 = generatedRow "Q100052008" "Q100116222" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100052008 P279 Q100116222"

review5Row007 : OntoCleanJSONRow
review5Row007 = generatedRow "Q1000492" "Q1090839" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000492 P279 Q1090839"

review5Row008 : OntoCleanJSONRow
review5Row008 = generatedRow "Q1001051" "Q109361415" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001051 P279 Q109361415"

review5Row009 : OntoCleanJSONRow
review5Row009 = generatedRow "Q1000371" "Q11248500" "P279" inScope "annotationRequired" roleFrame "candidate P366 projection" sourceEvidence labelHeuristic "wikidata-bhf-review-5.json" "Q1000371 P279 Q11248500"

review5Row010 : OntoCleanJSONRow
review5Row010 = generatedRow "Q1001045" "Q113494566" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001045 P279 Q113494566"

review5Row011 : OntoCleanJSONRow
review5Row011 = generatedRow "Q100000058" "Q11567059" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100000058 P279 Q11567059"

review5Row012 : OntoCleanJSONRow
review5Row012 = generatedRow "Q1001125" "Q1184270" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001125 P279 Q1184270"

review5Row013 : OntoCleanJSONRow
review5Row013 = generatedRow "Q100026" "Q1188543" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100026 P279 Q1188543"

review5Row014 : OntoCleanJSONRow
review5Row014 = generatedRow "Q1000120" "Q12510" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000120 P279 Q12510"

review5Row015 : OntoCleanJSONRow
review5Row015 = generatedRow "Q1000176" "Q1256296" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000176 P279 Q1256296"

review5Row016 : OntoCleanJSONRow
review5Row016 = generatedRow "Q1000660" "Q125977" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000660 P279 Q125977"

review5Row017 : OntoCleanJSONRow
review5Row017 = generatedRow "Q1000891" "Q12601035" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000891 P279 Q12601035"

review5Row018 : OntoCleanJSONRow
review5Row018 = generatedRow "Q100004761" "Q126793" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100004761 P279 Q126793"

review5Row019 : OntoCleanJSONRow
review5Row019 = generatedRow "Q1001125" "Q12754227" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001125 P279 Q12754227"

review5Row020 : OntoCleanJSONRow
review5Row020 = generatedRow "Q100026" "Q1309410" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100026 P279 Q1309410"

review5Row021 : OntoCleanJSONRow
review5Row021 = generatedRow "Q100023" "Q1318274" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100023 P279 Q1318274"

review5Row022 : OntoCleanJSONRow
review5Row022 = generatedRow "Q1001045" "Q1392538" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001045 P279 Q1392538"

review5Row023 : OntoCleanJSONRow
review5Row023 = generatedRow "Q1000777" "Q1410477" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000777 P279 Q1410477"

review5Row024 : OntoCleanJSONRow
review5Row024 = generatedRow "Q1001106" "Q1428072" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001106 P279 Q1428072"

review5Row025 : OntoCleanJSONRow
review5Row025 = generatedRow "Q1000855" "Q14371213" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000855 P279 Q14371213"

review5Row026 : OntoCleanJSONRow
review5Row026 = generatedRow "Q1000759" "Q143925" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000759 P279 Q143925"

review5Row027 : OntoCleanJSONRow
review5Row027 = generatedRow "Q100000058" "Q1622444" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100000058 P279 Q1622444"

review5Row028 : OntoCleanJSONRow
review5Row028 = generatedRow "Q100047" "Q16338" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100047 P279 Q16338"

review5Row029 : OntoCleanJSONRow
review5Row029 = generatedRow "Q1001103" "Q17165872" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001103 P279 Q17165872"

review5Row030 : OntoCleanJSONRow
review5Row030 = generatedRow "Q1000122" "Q17334923" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000122 P279 Q17334923"

review5Row031 : OntoCleanJSONRow
review5Row031 = generatedRow "Q100023" "Q1773882" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100023 P279 Q1773882"

review5Row032 : OntoCleanJSONRow
review5Row032 = generatedRow "Q100000058" "Q178743" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100000058 P279 Q178743"

review5Row033 : OntoCleanJSONRow
review5Row033 = generatedRow "Q1001051" "Q179461" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001051 P279 Q179461"

review5Row034 : OntoCleanJSONRow
review5Row034 = generatedRow "Q1000120" "Q181296" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000120 P279 Q181296"

review5Row035 : OntoCleanJSONRow
review5Row035 = generatedRow "Q1001103" "Q189447" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001103 P279 Q189447"

review5Row036 : OntoCleanJSONRow
review5Row036 = generatedRow "Q1000870" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000870 P279 Q19809676"

review5Row037 : OntoCleanJSONRow
review5Row037 = generatedRow "Q1000861" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000861 P279 Q19809676"

review5Row038 : OntoCleanJSONRow
review5Row038 = generatedRow "Q1000859" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000859 P279 Q19809676"

review5Row039 : OntoCleanJSONRow
review5Row039 = generatedRow "Q1000855" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000855 P279 Q19809676"

review5Row040 : OntoCleanJSONRow
review5Row040 = generatedRow "Q1000876" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000876 P279 Q19809676"

review5Row041 : OntoCleanJSONRow
review5Row041 = generatedRow "Q1000850" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000850 P279 Q19809676"

review5Row042 : OntoCleanJSONRow
review5Row042 = generatedRow "Q1000886" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000886 P279 Q19809676"

review5Row043 : OntoCleanJSONRow
review5Row043 = generatedRow "Q1000898" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000898 P279 Q19809676"

review5Row044 : OntoCleanJSONRow
review5Row044 = generatedRow "Q1000869" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000869 P279 Q19809676"

review5Row045 : OntoCleanJSONRow
review5Row045 = generatedRow "Q1000928" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000928 P279 Q19809676"

review5Row046 : OntoCleanJSONRow
review5Row046 = generatedRow "Q1000970" "Q19809676" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000970 P279 Q19809676"

review5Row047 : OntoCleanJSONRow
review5Row047 = generatedRow "Q1000660" "Q2030545" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000660 P279 Q2030545"

review5Row048 : OntoCleanJSONRow
review5Row048 = generatedRow "Q1000861" "Q2035475" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000861 P279 Q2035475"

review5Row049 : OntoCleanJSONRow
review5Row049 = generatedRow "Q1000870" "Q2035486" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000870 P279 Q2035486"

review5Row050 : OntoCleanJSONRow
review5Row050 = generatedRow "Q1001079" "Q2054106" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001079 P279 Q2054106"

review5Row051 : OntoCleanJSONRow
review5Row051 = generatedRow "Q1000371" "Q207434" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000371 P279 Q207434"

review5Row052 : OntoCleanJSONRow
review5Row052 = generatedRow "Q10000187" "Q208281" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000187 P279 Q208281"

review5Row053 : OntoCleanJSONRow
review5Row053 = generatedRow "Q1000876" "Q2093753" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000876 P279 Q2093753"

review5Row054 : OntoCleanJSONRow
review5Row054 = generatedRow "Q100052562" "Q21009855" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100052562 P279 Q21009855"

review5Row055 : OntoCleanJSONRow
review5Row055 = generatedRow "Q1000735" "Q21027021" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000735 P279 Q21027021"

review5Row056 : OntoCleanJSONRow
review5Row056 = generatedRow "Q1001059" "Q216200" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001059 P279 Q216200"

review5Row057 : OntoCleanJSONRow
review5Row057 = generatedRow "Q1000371" "Q2164232" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000371 P279 Q2164232"

review5Row058 : OntoCleanJSONRow
review5Row058 = generatedRow "Q1001059" "Q234460" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001059 P279 Q234460"

review5Row059 : OntoCleanJSONRow
review5Row059 = generatedRow "Q1000859" "Q2502316" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000859 P279 Q2502316"

review5Row060 : OntoCleanJSONRow
review5Row060 = generatedRow "L1370170-S1" "Q25522" "P279" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "L1370170-S1 P279 Q25522"

review5Row061 : OntoCleanJSONRow
review5Row061 = generatedRow "L1748793" "Q2633862" "P279" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "L1748793 P279 Q2633862"

review5Row062 : OntoCleanJSONRow
review5Row062 = generatedRow "Q1000759" "Q266018" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000759 P279 Q266018"

review5Row063 : OntoCleanJSONRow
review5Row063 = generatedRow "Q100052008" "Q27304565" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100052008 P279 Q27304565"

review5Row064 : OntoCleanJSONRow
review5Row064 = generatedRow "Q10000558" "Q28038718" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000558 P279 Q28038718"

review5Row065 : OntoCleanJSONRow
review5Row065 = generatedRow "Q1000891" "Q28051303" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000891 P279 Q28051303"

review5Row066 : OntoCleanJSONRow
review5Row066 = generatedRow "L1748793" "Q29374366" "P279" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "L1748793 P279 Q29374366"

review5Row067 : OntoCleanJSONRow
review5Row067 = generatedRow "Q10000573" "Q29973520" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000573 P279 Q29973520"

review5Row068 : OntoCleanJSONRow
review5Row068 = generatedRow "Q10000556" "Q30056294" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000556 P279 Q30056294"

review5Row069 : OntoCleanJSONRow
review5Row069 = generatedRow "Q10000566" "Q30057152" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000566 P279 Q30057152"

review5Row070 : OntoCleanJSONRow
review5Row070 = generatedRow "Q10000567" "Q30057182" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000567 P279 Q30057182"

review5Row071 : OntoCleanJSONRow
review5Row071 = generatedRow "Q10000562" "Q30159284" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000562 P279 Q30159284"

review5Row072 : OntoCleanJSONRow
review5Row072 = generatedRow "Q1001079" "Q307043" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001079 P279 Q307043"

review5Row073 : OntoCleanJSONRow
review5Row073 = generatedRow "Q1000176" "Q3088318" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000176 P279 Q3088318"

review5Row074 : OntoCleanJSONRow
review5Row074 = generatedRow "Q1000176" "Q3088323" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000176 P279 Q3088323"

review5Row075 : OntoCleanJSONRow
review5Row075 = generatedRow "Q100026" "Q320018" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100026 P279 Q320018"

review5Row076 : OntoCleanJSONRow
review5Row076 = generatedRow "Q10000187" "Q328272" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000187 P279 Q328272"

review5Row077 : OntoCleanJSONRow
review5Row077 = generatedRow "Q1000869" "Q3349873" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000869 P279 Q3349873"

review5Row078 : OntoCleanJSONRow
review5Row078 = generatedRow "Q1000928" "Q3407423" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000928 P279 Q3407423"

review5Row079 : OntoCleanJSONRow
review5Row079 = generatedRow "Q1000492" "Q3691017" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000492 P279 Q3691017"

review5Row080 : OntoCleanJSONRow
review5Row080 = generatedRow "L1370170-S1" "Q43012" "P279" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "L1370170-S1 P279 Q43012"

review5Row081 : OntoCleanJSONRow
review5Row081 = generatedRow "Q1000886" "Q4393008" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000886 P279 Q4393008"

review5Row082 : OntoCleanJSONRow
review5Row082 = generatedRow "Q100004761" "Q4544523" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100004761 P279 Q4544523"

review5Row083 : OntoCleanJSONRow
review5Row083 = generatedRow "Q100047" "Q473708" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100047 P279 Q473708"

review5Row084 : OntoCleanJSONRow
review5Row084 = generatedRow "Q1000371" "Q5674297" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000371 P279 Q5674297"

review5Row085 : OntoCleanJSONRow
review5Row085 = generatedRow "Q1000970" "Q576129" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000970 P279 Q576129"

review5Row086 : OntoCleanJSONRow
review5Row086 = generatedRow "Q10000566" "Q60038322" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000566 P279 Q60038322"

review5Row087 : OntoCleanJSONRow
review5Row087 = generatedRow "Q10000567" "Q60038322" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000567 P279 Q60038322"

review5Row088 : OntoCleanJSONRow
review5Row088 = generatedRow "Q10000562" "Q60038322" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000562 P279 Q60038322"

review5Row089 : OntoCleanJSONRow
review5Row089 = generatedRow "Q10000573" "Q60038322" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000573 P279 Q60038322"

review5Row090 : OntoCleanJSONRow
review5Row090 = generatedRow "Q10000558" "Q60038322" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000558 P279 Q60038322"

review5Row091 : OntoCleanJSONRow
review5Row091 = generatedRow "Q10000556" "Q60038322" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q10000556 P279 Q60038322"

review5Row092 : OntoCleanJSONRow
review5Row092 = generatedRow "Q1000777" "Q614806" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000777 P279 Q614806"

review5Row093 : OntoCleanJSONRow
review5Row093 = generatedRow "Q1000735" "Q63974036" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000735 P279 Q63974036"

review5Row094 : OntoCleanJSONRow
review5Row094 = generatedRow "Q1000120" "Q6543832" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000120 P279 Q6543832"

review5Row095 : OntoCleanJSONRow
review5Row095 = generatedRow "Q1000122" "Q66018460" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000122 P279 Q66018460"

review5Row096 : OntoCleanJSONRow
review5Row096 = generatedRow "Q100026" "Q69129709" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q100026 P279 Q69129709"

review5Row097 : OntoCleanJSONRow
review5Row097 = generatedRow "Q1000898" "Q699392" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000898 P279 Q699392"

review5Row098 : OntoCleanJSONRow
review5Row098 = generatedRow "Q1000850" "Q701487" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000850 P279 Q701487"

review5Row099 : OntoCleanJSONRow
review5Row099 = generatedRow "Q1000492" "Q71631512" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1000492 P279 Q71631512"

review5Row100 : OntoCleanJSONRow
review5Row100 = generatedRow "Q1001106" "Q7880715" "P279" inScope "annotationRequired" unresolved "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-5.json" "Q1001106 P279 Q7880715"

review5Rows : List OntoCleanJSONRow
review5Rows = review5Row001 ∷ review5Row002 ∷ review5Row003 ∷ review5Row004 ∷ review5Row005 ∷ review5Row006 ∷ review5Row007 ∷ review5Row008 ∷ review5Row009 ∷ review5Row010 ∷ review5Row011 ∷ review5Row012 ∷ review5Row013 ∷ review5Row014 ∷ review5Row015 ∷ review5Row016 ∷ review5Row017 ∷ review5Row018 ∷ review5Row019 ∷ review5Row020 ∷ review5Row021 ∷ review5Row022 ∷ review5Row023 ∷ review5Row024 ∷ review5Row025 ∷ review5Row026 ∷ review5Row027 ∷ review5Row028 ∷ review5Row029 ∷ review5Row030 ∷ review5Row031 ∷ review5Row032 ∷ review5Row033 ∷ review5Row034 ∷ review5Row035 ∷ review5Row036 ∷ review5Row037 ∷ review5Row038 ∷ review5Row039 ∷ review5Row040 ∷ review5Row041 ∷ review5Row042 ∷ review5Row043 ∷ review5Row044 ∷ review5Row045 ∷ review5Row046 ∷ review5Row047 ∷ review5Row048 ∷ review5Row049 ∷ review5Row050 ∷ review5Row051 ∷ review5Row052 ∷ review5Row053 ∷ review5Row054 ∷ review5Row055 ∷ review5Row056 ∷ review5Row057 ∷ review5Row058 ∷ review5Row059 ∷ review5Row060 ∷ review5Row061 ∷ review5Row062 ∷ review5Row063 ∷ review5Row064 ∷ review5Row065 ∷ review5Row066 ∷ review5Row067 ∷ review5Row068 ∷ review5Row069 ∷ review5Row070 ∷ review5Row071 ∷ review5Row072 ∷ review5Row073 ∷ review5Row074 ∷ review5Row075 ∷ review5Row076 ∷ review5Row077 ∷ review5Row078 ∷ review5Row079 ∷ review5Row080 ∷ review5Row081 ∷ review5Row082 ∷ review5Row083 ∷ review5Row084 ∷ review5Row085 ∷ review5Row086 ∷ review5Row087 ∷ review5Row088 ∷ review5Row089 ∷ review5Row090 ∷ review5Row091 ∷ review5Row092 ∷ review5Row093 ∷ review5Row094 ∷ review5Row095 ∷ review5Row096 ∷ review5Row097 ∷ review5Row098 ∷ review5Row099 ∷ review5Row100 ∷ []

review5RowCount : Nat
review5RowCount = rowLength review5Rows
review5RowCountTheorem : review5RowCount ≡ 100
review5RowCountTheorem = refl

review6Row001 : OntoCleanJSONRow
review6Row001 = generatedRow "L1562117-F2" "Q103808" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1562117-F2 P366 Q103808"

review6Row002 : OntoCleanJSONRow
review6Row002 = generatedRow "L1562115-S1" "Q103808" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1562115-S1 P366 Q103808"

review6Row003 : OntoCleanJSONRow
review6Row003 = generatedRow "L1529307-F1" "Q10673859" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1529307-F1 P366 Q10673859"

review6Row004 : OntoCleanJSONRow
review6Row004 = generatedRow "L1369777-S1" "Q1073121" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369777-S1 P366 Q1073121"

review6Row005 : OntoCleanJSONRow
review6Row005 = generatedRow "L1136695" "Q1084" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1136695 P366 Q1084"

review6Row006 : OntoCleanJSONRow
review6Row006 = generatedRow "L1375688-S1" "Q11451" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375688-S1 P366 Q11451"

review6Row007 : OntoCleanJSONRow
review6Row007 = generatedRow "L1370163-S1" "Q11460" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370163-S1 P366 Q11460"

review6Row008 : OntoCleanJSONRow
review6Row008 = generatedRow "L1132868" "Q1148747" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1132868 P366 Q1148747"

review6Row009 : OntoCleanJSONRow
review6Row009 = generatedRow "L1160034" "Q122827068" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1160034 P366 Q122827068"

review6Row010 : OntoCleanJSONRow
review6Row010 = generatedRow "L616984" "Q124794" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L616984 P366 Q124794"

review6Row011 : OntoCleanJSONRow
review6Row011 = generatedRow "L1370108-S1" "Q12684" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370108-S1 P366 Q12684"

review6Row012 : OntoCleanJSONRow
review6Row012 = generatedRow "L1369413-S1" "Q12773274" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369413-S1 P366 Q12773274"

review6Row013 : OntoCleanJSONRow
review6Row013 = generatedRow "L1369812-S1" "Q12953686" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369812-S1 P366 Q12953686"

review6Row014 : OntoCleanJSONRow
review6Row014 = generatedRow "L1365080-S1" "Q12953686" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1365080-S1 P366 Q12953686"

review6Row015 : OntoCleanJSONRow
review6Row015 = generatedRow "L1819932" "Q13134146" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1819932 P366 Q13134146"

review6Row016 : OntoCleanJSONRow
review6Row016 = generatedRow "L1369177-S1" "Q132241" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369177-S1 P366 Q132241"

review6Row017 : OntoCleanJSONRow
review6Row017 = generatedRow "L725314" "Q13378080" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L725314 P366 Q13378080"

review6Row018 : OntoCleanJSONRow
review6Row018 = generatedRow "L1369549-S1" "Q1367353" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369549-S1 P366 Q1367353"

review6Row019 : OntoCleanJSONRow
review6Row019 = generatedRow "L1375312-S1" "Q1402889" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375312-S1 P366 Q1402889"

review6Row020 : OntoCleanJSONRow
review6Row020 = generatedRow "L2110" "Q1478451" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L2110 P366 Q1478451"

review6Row021 : OntoCleanJSONRow
review6Row021 = generatedRow "L1365295-S1" "Q14820887" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1365295-S1 P366 Q14820887"

review6Row022 : OntoCleanJSONRow
review6Row022 = generatedRow "L1375688-S1" "Q1651044" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375688-S1 P366 Q1651044"

review6Row023 : OntoCleanJSONRow
review6Row023 = generatedRow "L1370096-S1" "Q1778821" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370096-S1 P366 Q1778821"

review6Row024 : OntoCleanJSONRow
review6Row024 = generatedRow "L1369865-S1" "Q182940" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369865-S1 P366 Q182940"

review6Row025 : OntoCleanJSONRow
review6Row025 = generatedRow "L1370361-S1" "Q196751" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370361-S1 P366 Q196751"

review6Row026 : OntoCleanJSONRow
review6Row026 = generatedRow "L1375653-S1" "Q196751" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375653-S1 P366 Q196751"

review6Row027 : OntoCleanJSONRow
review6Row027 = generatedRow "L732806" "Q20001315" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L732806 P366 Q20001315"

review6Row028 : OntoCleanJSONRow
review6Row028 = generatedRow "L725098" "Q200538" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L725098 P366 Q200538"

review6Row029 : OntoCleanJSONRow
review6Row029 = generatedRow "L1582247-S1" "Q210272" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1582247-S1 P366 Q210272"

review6Row030 : OntoCleanJSONRow
review6Row030 = generatedRow "L1370434-S1" "Q213449" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370434-S1 P366 Q213449"

review6Row031 : OntoCleanJSONRow
review6Row031 = generatedRow "L1375682-S1" "Q213449" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375682-S1 P366 Q213449"

review6Row032 : OntoCleanJSONRow
review6Row032 = generatedRow "L1375770-S1" "Q213449" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375770-S1 P366 Q213449"

review6Row033 : OntoCleanJSONRow
review6Row033 = generatedRow "L1375189-S1" "Q213449" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375189-S1 P366 Q213449"

review6Row034 : OntoCleanJSONRow
review6Row034 = generatedRow "L1375180-S1" "Q213449" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375180-S1 P366 Q213449"

review6Row035 : OntoCleanJSONRow
review6Row035 = generatedRow "L1371065-S1" "Q213449" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371065-S1 P366 Q213449"

review6Row036 : OntoCleanJSONRow
review6Row036 = generatedRow "L1821400" "Q213449" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1821400 P366 Q213449"

review6Row037 : OntoCleanJSONRow
review6Row037 = generatedRow "L1371040-S1" "Q213449" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371040-S1 P366 Q213449"

review6Row038 : OntoCleanJSONRow
review6Row038 = generatedRow "L1369457-S1" "Q2138622" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369457-S1 P366 Q2138622"

review6Row039 : OntoCleanJSONRow
review6Row039 = generatedRow "L1369452-S1" "Q2138622" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369452-S1 P366 Q2138622"

review6Row040 : OntoCleanJSONRow
review6Row040 = generatedRow "L1524591-S1" "Q231043" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1524591-S1 P366 Q231043"

review6Row041 : OntoCleanJSONRow
review6Row041 = generatedRow "L732806" "Q2366864" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L732806 P366 Q2366864"

review6Row042 : OntoCleanJSONRow
review6Row042 = generatedRow "L1365293-S1" "Q2736" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1365293-S1 P366 Q2736"

review6Row043 : OntoCleanJSONRow
review6Row043 = generatedRow "L1524591-S1" "Q2824657" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1524591-S1 P366 Q2824657"

review6Row044 : OntoCleanJSONRow
review6Row044 = generatedRow "L1365080-S1" "Q315" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1365080-S1 P366 Q315"

review6Row045 : OntoCleanJSONRow
review6Row045 = generatedRow "L1371037-S1" "Q32489" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371037-S1 P366 Q32489"

review6Row046 : OntoCleanJSONRow
review6Row046 = generatedRow "L1130800-S1" "Q3305941" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1130800-S1 P366 Q3305941"

review6Row047 : OntoCleanJSONRow
review6Row047 = generatedRow "L651835" "Q37129240" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L651835 P366 Q37129240"

review6Row048 : OntoCleanJSONRow
review6Row048 = generatedRow "L1370314-S1" "Q381155" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370314-S1 P366 Q381155"

review6Row049 : OntoCleanJSONRow
review6Row049 = generatedRow "L1369578-S1" "Q385378" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369578-S1 P366 Q385378"

review6Row050 : OntoCleanJSONRow
review6Row050 = generatedRow "L1413058-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1413058-S1 P366 Q38695"

review6Row051 : OntoCleanJSONRow
review6Row051 = generatedRow "L1370927-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370927-S1 P366 Q38695"

review6Row052 : OntoCleanJSONRow
review6Row052 = generatedRow "L1370379-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370379-S1 P366 Q38695"

review6Row053 : OntoCleanJSONRow
review6Row053 = generatedRow "L1370323-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370323-S1 P366 Q38695"

review6Row054 : OntoCleanJSONRow
review6Row054 = generatedRow "L1371065-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371065-S1 P366 Q38695"

review6Row055 : OntoCleanJSONRow
review6Row055 = generatedRow "L1369614-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369614-S1 P366 Q38695"

review6Row056 : OntoCleanJSONRow
review6Row056 = generatedRow "L1371608-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371608-S1 P366 Q38695"

review6Row057 : OntoCleanJSONRow
review6Row057 = generatedRow "L1370330-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370330-S1 P366 Q38695"

review6Row058 : OntoCleanJSONRow
review6Row058 = generatedRow "L1375558-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375558-S1 P366 Q38695"

review6Row059 : OntoCleanJSONRow
review6Row059 = generatedRow "L1375153-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375153-S1 P366 Q38695"

review6Row060 : OntoCleanJSONRow
review6Row060 = generatedRow "L1370196-S1" "Q38695" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370196-S1 P366 Q38695"

review6Row061 : OntoCleanJSONRow
review6Row061 = generatedRow "L46276-S1" "Q4" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L46276-S1 P366 Q4"

review6Row062 : OntoCleanJSONRow
review6Row062 = generatedRow "L1129313-S4" "Q4080918" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1129313-S4 P366 Q4080918"

review6Row063 : OntoCleanJSONRow
review6Row063 = generatedRow "L1370096-S1" "Q4173974" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370096-S1 P366 Q4173974"

review6Row064 : OntoCleanJSONRow
review6Row064 = generatedRow "L1369373-S1" "Q420" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369373-S1 P366 Q420"

review6Row065 : OntoCleanJSONRow
review6Row065 = generatedRow "L35183-S1" "Q43747" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L35183-S1 P366 Q43747"

review6Row066 : OntoCleanJSONRow
review6Row066 = generatedRow "L47046-S3" "Q43747" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L47046-S3 P366 Q43747"

review6Row067 : OntoCleanJSONRow
review6Row067 = generatedRow "L1370108-S1" "Q44539" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370108-S1 P366 Q44539"

review6Row068 : OntoCleanJSONRow
review6Row068 = generatedRow "L1375110-S1" "Q47273" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375110-S1 P366 Q47273"

review6Row069 : OntoCleanJSONRow
review6Row069 = generatedRow "L1422132-S1" "Q473746" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1422132-S1 P366 Q473746"

review6Row070 : OntoCleanJSONRow
review6Row070 = generatedRow "L1422132-S2" "Q4810386" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1422132-S2 P366 Q4810386"

review6Row071 : OntoCleanJSONRow
review6Row071 = generatedRow "L1370108-S1" "Q49836" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370108-S1 P366 Q49836"

review6Row072 : OntoCleanJSONRow
review6Row072 = generatedRow "L6310" "Q52431970" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L6310 P366 Q52431970"

review6Row073 : OntoCleanJSONRow
review6Row073 = generatedRow "L1132881" "Q55237120" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1132881 P366 Q55237120"

review6Row074 : OntoCleanJSONRow
review6Row074 = generatedRow "L124595-S1" "Q56312399" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L124595-S1 P366 Q56312399"

review6Row075 : OntoCleanJSONRow
review6Row075 = generatedRow "L19340-F1" "Q56598130" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L19340-F1 P366 Q56598130"

review6Row076 : OntoCleanJSONRow
review6Row076 = generatedRow "L19340-F2" "Q56598132" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L19340-F2 P366 Q56598132"

review6Row077 : OntoCleanJSONRow
review6Row077 = generatedRow "L1375595-S1" "Q64617960" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375595-S1 P366 Q64617960"

review6Row078 : OntoCleanJSONRow
review6Row078 = generatedRow "L1795005" "Q6537379" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1795005 P366 Q6537379"

review6Row079 : OntoCleanJSONRow
review6Row079 = generatedRow "L1371380-S1" "Q666242" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371380-S1 P366 Q666242"

review6Row080 : OntoCleanJSONRow
review6Row080 = generatedRow "L1371050-S1" "Q67580447" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371050-S1 P366 Q67580447"

review6Row081 : OntoCleanJSONRow
review6Row081 = generatedRow "L1371380-S1" "Q752006" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371380-S1 P366 Q752006"

review6Row082 : OntoCleanJSONRow
review6Row082 = generatedRow "L1422132-S3" "Q775842" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1422132-S3 P366 Q775842"

review6Row083 : OntoCleanJSONRow
review6Row083 = generatedRow "L1365080-S1" "Q8091" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1365080-S1 P366 Q8091"

review6Row084 : OntoCleanJSONRow
review6Row084 = generatedRow "L725314" "Q813966" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L725314 P366 Q813966"

review6Row085 : OntoCleanJSONRow
review6Row085 = generatedRow "L1310744-S1" "Q8242" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1310744-S1 P366 Q8242"

review6Row086 : OntoCleanJSONRow
review6Row086 = generatedRow "L1369777-S1" "Q82642" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369777-S1 P366 Q82642"

review6Row087 : OntoCleanJSONRow
review6Row087 = generatedRow "L1369561-S1" "Q827742" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369561-S1 P366 Q827742"

review6Row088 : OntoCleanJSONRow
review6Row088 = generatedRow "L1369441-S1" "Q827742" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369441-S1 P366 Q827742"

review6Row089 : OntoCleanJSONRow
review6Row089 = generatedRow "L1369560-S1" "Q827742" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369560-S1 P366 Q827742"

review6Row090 : OntoCleanJSONRow
review6Row090 = generatedRow "L1370183-S1" "Q827742" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370183-S1 P366 Q827742"

review6Row091 : OntoCleanJSONRow
review6Row091 = generatedRow "L1369122-S1" "Q876776" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369122-S1 P366 Q876776"

review6Row092 : OntoCleanJSONRow
review6Row092 = generatedRow "L1369804-S1" "Q876776" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369804-S1 P366 Q876776"

review6Row093 : OntoCleanJSONRow
review6Row093 = generatedRow "L1365290-S1" "Q9158768" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1365290-S1 P366 Q9158768"

review6Row094 : OntoCleanJSONRow
review6Row094 = generatedRow "L1412982-S1" "Q9158768" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1412982-S1 P366 Q9158768"

review6Row095 : OntoCleanJSONRow
review6Row095 = generatedRow "L1375558-S1" "Q9158768" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1375558-S1 P366 Q9158768"

review6Row096 : OntoCleanJSONRow
review6Row096 = generatedRow "L1371608-S1" "Q9158768" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371608-S1 P366 Q9158768"

review6Row097 : OntoCleanJSONRow
review6Row097 = generatedRow "L1370175-S1" "Q9158768" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370175-S1 P366 Q9158768"

review6Row098 : OntoCleanJSONRow
review6Row098 = generatedRow "L1369450-S1" "Q945237" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1369450-S1 P366 Q945237"

review6Row099 : OntoCleanJSONRow
review6Row099 = generatedRow "L1371050-S1" "Q9530" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1371050-S1 P366 Q9530"

review6Row100 : OntoCleanJSONRow
review6Row100 = generatedRow "L1370312-S1" "Q961751" "P366" outOfScope "nonQEntity" outOfScope "hold unresolved" sourceEvidence annotationRequired "wikidata-bhf-review-6.json" "L1370312-S1 P366 Q961751"

review6Rows : List OntoCleanJSONRow
review6Rows = review6Row001 ∷ review6Row002 ∷ review6Row003 ∷ review6Row004 ∷ review6Row005 ∷ review6Row006 ∷ review6Row007 ∷ review6Row008 ∷ review6Row009 ∷ review6Row010 ∷ review6Row011 ∷ review6Row012 ∷ review6Row013 ∷ review6Row014 ∷ review6Row015 ∷ review6Row016 ∷ review6Row017 ∷ review6Row018 ∷ review6Row019 ∷ review6Row020 ∷ review6Row021 ∷ review6Row022 ∷ review6Row023 ∷ review6Row024 ∷ review6Row025 ∷ review6Row026 ∷ review6Row027 ∷ review6Row028 ∷ review6Row029 ∷ review6Row030 ∷ review6Row031 ∷ review6Row032 ∷ review6Row033 ∷ review6Row034 ∷ review6Row035 ∷ review6Row036 ∷ review6Row037 ∷ review6Row038 ∷ review6Row039 ∷ review6Row040 ∷ review6Row041 ∷ review6Row042 ∷ review6Row043 ∷ review6Row044 ∷ review6Row045 ∷ review6Row046 ∷ review6Row047 ∷ review6Row048 ∷ review6Row049 ∷ review6Row050 ∷ review6Row051 ∷ review6Row052 ∷ review6Row053 ∷ review6Row054 ∷ review6Row055 ∷ review6Row056 ∷ review6Row057 ∷ review6Row058 ∷ review6Row059 ∷ review6Row060 ∷ review6Row061 ∷ review6Row062 ∷ review6Row063 ∷ review6Row064 ∷ review6Row065 ∷ review6Row066 ∷ review6Row067 ∷ review6Row068 ∷ review6Row069 ∷ review6Row070 ∷ review6Row071 ∷ review6Row072 ∷ review6Row073 ∷ review6Row074 ∷ review6Row075 ∷ review6Row076 ∷ review6Row077 ∷ review6Row078 ∷ review6Row079 ∷ review6Row080 ∷ review6Row081 ∷ review6Row082 ∷ review6Row083 ∷ review6Row084 ∷ review6Row085 ∷ review6Row086 ∷ review6Row087 ∷ review6Row088 ∷ review6Row089 ∷ review6Row090 ∷ review6Row091 ∷ review6Row092 ∷ review6Row093 ∷ review6Row094 ∷ review6Row095 ∷ review6Row096 ∷ review6Row097 ∷ review6Row098 ∷ review6Row099 ∷ review6Row100 ∷ []

review6RowCount : Nat
review6RowCount = rowLength review6Rows
review6RowCountTheorem : review6RowCount ≡ 100
review6RowCountTheorem = refl

allReviewRows : List OntoCleanJSONRow
allReviewRows = review5Rows ++ review6Rows

allRowsCount : Nat
allRowsCount = rowLength allReviewRows
allRowsCountTheorem : allRowsCount ≡ 200
allRowsCountTheorem = refl

scopeCount : {A : Set} → (A → ScopeStatus) → List A → Nat
scopeCount f [] = zero
scopeCount f (x ∷ xs) with f x
... | inScope = suc (scopeCount f xs)
... | outOfScope = scopeCount f xs

outOfScopeCount : {A : Set} → (A → ScopeStatus) → List A → Nat
outOfScopeCount f [] = zero
outOfScopeCount f (x ∷ xs) with f x
... | inScope = outOfScopeCount f xs
... | outOfScope = suc (outOfScopeCount f xs)

rowScope : OntoCleanJSONRow → ScopeStatus
rowScope = OntoCleanJSONRow.rowScope

inScopeCountTheorem : scopeCount rowScope allReviewRows ≡ 96
inScopeCountTheorem = refl

outOfScopeCountTheorem : outOfScopeCount rowScope allReviewRows ≡ 104
outOfScopeCountTheorem = refl

claimSourceEvidenceCount : List OntoCleanJSONRow → Nat
claimSourceEvidenceCount [] = zero
claimSourceEvidenceCount (x ∷ xs) with OntoCleanJSONRow.claimEvidenceBasisJSON x
... | sourceEvidence = suc (claimSourceEvidenceCount xs)
... | _ = claimSourceEvidenceCount xs

claimSourceEvidenceCountTheorem : claimSourceEvidenceCount allReviewRows ≡ 200
claimSourceEvidenceCountTheorem = refl

statusCount : BackboneStatus → List OntoCleanJSONRow → Nat
statusCount wanted [] = zero
statusCount wanted (x ∷ xs) with OntoCleanJSONRow.backboneStatusJSON x | wanted
... | backbone | backbone = suc (statusCount wanted xs)
... | residual | residual = suc (statusCount wanted xs)
... | forbidden | forbidden = suc (statusCount wanted xs)
... | unresolvedStatus | unresolvedStatus = suc (statusCount wanted xs)
... | _ | _ = statusCount wanted xs

unresolvedCountTheorem : statusCount unresolvedStatus allReviewRows ≡ 200
unresolvedCountTheorem = refl

forbiddenCountTheorem : statusCount forbidden allReviewRows ≡ 0
forbiddenCountTheorem = refl

admissibleCountTheorem : statusCount backbone allReviewRows ≡ 0
admissibleCountTheorem = refl

residualCountTheorem : statusCount residual allReviewRows ≡ 0
residualCountTheorem = refl

review5RowsIndividuallyTyped : Bool
review5RowsIndividuallyTyped = false

review6RowsIndividuallyTyped : Bool
review6RowsIndividuallyTyped = false
