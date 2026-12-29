module DASHI.Biology.AliceBrownExternalitySourceInstantiationExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownCorpusLoom as Loom
import DASHI.Governance.ExternalityFormalisationCoreExact as Core

record SourceExternalityReceipt : Set₁ where
  constructor source-externality-receipt
  field
    sourceKey : String
    mechanism : Core.ExternalityMechanism
    affectedParty : String
    beneficiary : String
    burdenBearer : String
    authorityHolderOrAdapter : String
    evidence : Core.EvidenceStatus
    boundary : String

open SourceExternalityReceipt public

sourceExternalityReceipts : List SourceExternalityReceipt
sourceExternalityReceipts =
  source-externality-receipt
    "oef-online-engagement-framework-2018"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "oef-conceptual-framework-2022"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "nudge-protocol-2023"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "nudge-effectiveness-2024"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "student-perceptions-online-engagement-2023"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "online-engagement-fatigue-2023"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "online-strategies-instructors-2026"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "ajet-oef-ai-feedback-2024"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "student-voice-epistemic-expansion-2026"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "ecology-of-data-custodianship-2025"
    Core.extraction
    "children/families/communities"
    "researchers/institutions"
    "children/families/Country"
    "Indigenous Country adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "humour-online-engagement-2026"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "teacher-education-online-strategies-2026"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "oef-redesign-design-experiment-2025"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "successful-knowledge-transfer-ecec-2025"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "ecec-collaborative-partnerships-2025"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "satisfaction-enrolment-location-2024"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "parental-allyship-dyslexia-conceptual-2024"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "advocacy-allyship-dyslexia-2024"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "rapport-sensitive-interviews-2024"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "healthy-kids-capacity-building-2023"
    Core.extraction
    "children/families/communities"
    "researchers/institutions"
    "children/families/Country"
    "Indigenous Country adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "pivoting-online-engagement-2023"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "lms-video-log-engagement-2022"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "empirical-nudge-intervention-2023"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "course-specific-nudging-2021"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "critical-reflection-online-engagement-2021"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "successful-knowledge-transfer-ecec-2020"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "disengaged-learning-analytics-nudging-2019"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "che-principles-dialogical-interviews-2017"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "critical-narrative-border-crossing-2016"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "parents-screen-time-interpretations-2016"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "fear-independent-physical-activity-2013"
    Core.extraction
    "children/families/communities"
    "researchers/institutions"
    "children/families/Country"
    "Indigenous Country adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "professional-development-realisation-2013"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "international-teachers-crossing-over-2010"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "people-pedagogy-connection-2010"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "student-perspectives-scholarship-2009"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "transnational-pedagogy-policy-practice-2008"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "collaborative-professional-learning-practicum-2008"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "pre-service-child-protection-understandings-2008"
    Core.extraction
    "children/families/communities"
    "researchers/institutions"
    "children/families/Country"
    "Indigenous Country adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "sociocultural-engagement-chapter-2025"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "online-student-engagement-handbook-chapter-2024"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "institutional-pedagogy-journey-2013"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "five-principles-pedagogy-review-2013"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "principles-to-practice-learning-2013"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "student-learning-experiences-five-principles-2013"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "student-context-pedagogy-2013"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "staff-perspectives-five-principles-2013"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "salt-fellowship-learning-2013"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "sustainability-flexibility-pedagogy-2013"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "responsive-agile-institutional-pedagogy-2013"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "paediatric-inactivity-context-2008"
    Core.extraction
    "children/families/communities"
    "researchers/institutions"
    "children/families/Country"
    "Indigenous Country adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "cognitive-social-teacher-presence-2007"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "herdsa-guide-online-engagement-2023"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "respectful-research-young-families-2019"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "producing-pedagogy-2013"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "kids-more-zip-2010"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "kids-more-zip-2008"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "ekindy-capacity-report-2023"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "conversation-online-lectures-2025"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "underrepresented-students-online-engagement-2025"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "learning-analytics-interventionalist-2024"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "nudge-or-badge-2024"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "nudge-nag-conundrum-2023"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "five-conditions-online-engagement-2023"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "nudging-timely-recordings-2019"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "critical-times-nudge-2018"
    Core.classification
    "students and educators"
    "institutions/platforms"
    "students/data subjects"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "cyfa-state-of-children-2014"
    Core.extraction
    "children/families/communities"
    "researchers/institutions"
    "children/families/Country"
    "Indigenous Country adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "(re)visioning-ecec-pedagogy-2012"
    Core.standardisation
    "students/educators"
    "institutions/standards bodies"
    "dissenting/marginalised participants"
    "institutional power adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "winning-formula-2010-2006"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "international-salt-tool-2010"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "south-burnett-early-movement-2009"
    Core.extraction
    "children/families/communities"
    "researchers/institutions"
    "children/families/Country"
    "Indigenous Country adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "phd-new-frontier-2012"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "transition-retention-undergraduate-report-2006"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "connecting-with-kids-cards-2009"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "infant-massage-nappy-aerobics-2007"
    Core.formalisation
    "participants and situated knowers"
    "researchers/institutions"
    "formalised participants"
    "epistemic/feminist adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "quality-care-early-childhood-dvd-2006"
    Core.institutionalisation
    "learners/practitioners"
    "resource owners/institutions"
    "users/workers/communities"
    "political economy adapter"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "peer-engaged-learning-2026"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "sotl-place-legacy-2025"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "five-cs-research-2025"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "trauma-toxic-stress-2023"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "trauma-brain-2021"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "connecting-kids-townsville-2018"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "connecting-kids-first5-forever-2018"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "power-lunches-2014"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "gladwrapped-tafe-2013"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "gladwrapped-invitation-to-play-2012"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "power-lunches-mcsa-2011"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "floating-clouds-2009"
    Core.institutionalisation
    "professional audiences"
    "institutions/resource owners"
    "audiences/practitioners"
    "neutral core"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "under-review-widening-doors-he"
    Core.formalisation
    "review-stage authors/readers"
    "future publication systems"
    "unresolved metadata"
    "review-status gate"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "under-review-five-cs-formula"
    Core.formalisation
    "review-stage authors/readers"
    "future publication systems"
    "unresolved metadata"
    "review-status gate"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "under-review-online-engagement-framework"
    Core.formalisation
    "review-stage authors/readers"
    "future publication systems"
    "unresolved metadata"
    "review-status gate"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "under-review-online-strategies-instructors"
    Core.formalisation
    "review-stage authors/readers"
    "future publication systems"
    "unresolved metadata"
    "review-status gate"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "under-review-humour-online-engagement"
    Core.formalisation
    "review-stage authors/readers"
    "future publication systems"
    "unresolved metadata"
    "review-status gate"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷
  source-externality-receipt
    "under-review-elearning-model-early-childhood"
    Core.formalisation
    "review-stage authors/readers"
    "future publication systems"
    "unresolved metadata"
    "review-status gate"
    Core.formalCandidate
    "Candidate externality instantiation from source type and structural fibre; source-specific effects require primary evidence."
  ∷ []

sourceExternalityReceiptCount : Nat
sourceExternalityReceiptCount = 93

sourceExternalityReceiptCountIs93 :
  sourceExternalityReceiptCount ≡ 93
sourceExternalityReceiptCountIs93 = refl

canonicalCorpus : Loom.AliceBrownCorpusLoom
canonicalCorpus = Loom.canonicalAliceBrownCorpusLoom

externalityInstantiationIsPromotionFree : Bool
externalityInstantiationIsPromotionFree = false

externalityInstantiationIsPromotionFreeIsFalse :
  externalityInstantiationIsPromotionFree ≡ false
externalityInstantiationIsPromotionFreeIsFalse = refl

externalityBoundary : String
externalityBoundary =
  "All 93 receipts are candidate structural instantiations. They do not claim that the source observed the listed externality, that the externality caused an outcome, or that the source authors proposed the DASHI mechanism."
