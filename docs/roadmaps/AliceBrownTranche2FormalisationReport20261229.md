# Alice Brown tranche 2 — ten-source formalisation report

**Branch:** `codex/alice-brown-tranche1-ten-formalisation-20261229`  
**Scope:** source-local formalisation using the tranche-1 schema and existing DASHI prior-art anchors.

## Formal spine

For each source (P_i), let (X_i) be its domain, (O_i:X_i\to Y_i) its source observation, (operatorname{Adm}_i\subseteq Y_i) its admissible interpretation space, and (T_i:X_i\to X_i') its intervention, redesign, transfer or interpretive transformation.

The source-local claim shape is:

[
x\xrightarrow{O_i}\text{evidence}
\xrightarrow{\operatorname{Adm}_i}\text{admissible interpretation}
\xrightarrow{T_i}\text{refined practice}.
]

The tranche reuses the established exact same-object/intertwiner spine:

[
\iota\circ\rho_{369}(g)=\rho_M(g)\circ\iota.
]

This is structural transport. It does not convert a source paper into a universal causal theorem.

## Ten records

| # | Source | Formal operation | Prior-art anchor |
|---:|---|---|---|
| 1 | Pabel, Brown & Pryce (2026), humour and online engagement | Context-sensitive intervention with rationale, fit and safety gates | OEF |
| 2 | Getenet et al. (2026), student-identified teacher-education strategies | Student observer expands the admissible consumer family | Student voice/agency |
| 3 | Fanshawe, Brown & Redmond (2025), OEF redesign | Audit residual followed by design refinement | OEF |
| 4 | Sharpe, Andrews & Brown (2025), successful knowledge transfer | Path completion from professional development to sustained practice | Ecology/context |
| 5 | Mason, Brown & Carter (2025), collaborative partnerships | Relational boundary compatibility and gluing | Student voice/agency |
| 6 | Biswas et al. (2024), satisfaction and enrolment | Moderated interaction (S\times M) in longitudinal institutional data | Engagement observation |
| 7 | Leslie, Brown & Larsen (2024), parental allyship | Non-separable disability-experience lens | Student voice/agency |
| 8 | Leslie et al. (2024), advocacy and allyship | Situated experience distinguishes adjacent relational constructs | Student voice/agency |
| 9 | Leslie et al. (2024), rapport-sensitive interviews | Ethical/methodological gate preserving vulnerable-participant context | Ecology/context |
| 10 | Brown et al. (2023), Healthy Kids | Capacity-building path with implementation residuals | Ecology/context |

## Source-specific formal shapes

### 1. Humour

[
h:X_{course}\to X_{course}'
]

with:

[
\operatorname{Adm}(h)
\Longleftrightarrow
\operatorname{Rationale}(h)
\land\operatorname{Fit}(h)
\land\operatorname{Safety}(h).
]

Humour is not equated with engagement:

[
h(x)\not\Rightarrow\operatorname{Engaged}(x).
]

### 2. Student-identified strategies

Let (O_R) be researcher-defined observation and (O_S) student-defined observation.

[
O_R(x)=O_R(y)
\not\Rightarrow
O_S(x)=O_S(y).
]

The student observer can therefore reduce the residual of the researcher-only consumer:

[
\operatorname{Res}(O_R)
\supseteq
\operatorname{Res}(O_R,O_S).
]

### 3. OEF redesign

[
R_n
=
O_{target}-O_{OEF}(x_n),
qquad
x_{n+1}=\operatorname{Redesign}(x_n,R_n).
]

The study-local refinement condition is:

[
d_{369}igl(O_{OEF}(x_{n+1}),O_{target}igr)
\le
d_{369}igl(O_{OEF}(x_n),O_{target}igr).
]

This is a witnessed refinement, not a universal contraction theorem.

### 4. Knowledge transfer

[
k_0\to k_1\to k_2\to k_3\to k_4
]

where the path runs from knowledge need, acquisition and sense-making through application to sustained practice.

Meta-strategic leadership is an enabling map:

[
L_{meta}:
\operatorname{Adm}(k_j)
\to
\operatorname{Adm}(k_{j+1}).
]

It is not a sufficient universal cause of transfer.

### 5. Collaborative partnerships

For relational surfaces (P_f) and (P_e):

[
P_f\cup_{B_{fe}}P_e
]

is admissible only if:

[
O_f|_{B_{fe}}=O_e|_{B_{fe}}.
]

Otherwise:

[
R_{fe}
=
O_f|_{B_{fe}}-O_e|_{B_{fe}}
]

is a partnership residual.

### 6. Satisfaction and enrolment

[
E_{it}
=
\beta_0+\beta_1S_{it}+\beta_2M_i
+\beta_3(S_{it}M_i)+\gamma^TZ_{it}
+\mu_i+\lambda_t+\varepsilon_{it}.
]

The location-moderation claim is:

[
\frac{\partial E}{\partial S}
=
\begin{cases}
\beta_1,&M=0,\\
\beta_1+\beta_3,&M=1.
\end{cases}
]

The interaction is bounded by the design and is not automatically causal.

### 7–8. Allyship and advocacy

The formal object is a situated relational distinction:

[
A_{parent}(x)\neq L_{parent}(x)
]

unless the source evidence supplies the relevant equivalence.

The intersectional condition is non-separability:

[
\exists x,y:
\left(\forall a,;O_a(x)=O_a(y)\right)
\land
O_{joint}(x)\neq O_{joint}(y).
]

### 9. Rapport

Rapport is an admissibility condition on the evidence path:

[
\operatorname{Adm}(O_{interview})
\Longrightarrow
\operatorname{Safety}
\land
\operatorname{ContextPreservation}
\land
\operatorname{ParticipantRespect}.
]

Rapport does not guarantee disclosure or complete recovery of experience.

### 10. Healthy Kids

Capacity building is represented as a path:

[
c_0\to c_1\to c_2\to c_3
]

from capability need through participation and implementation to maintained practice.

The residual is:

[
R_{capacity}
=
\operatorname{TargetCapability}
-
\operatorname{ObservedImplementation}.
]

Capacity building is therefore not identified with universal health or behavioural outcomes.

## Aggregate result

The second tranche extends the first without creating a separate ontology:

[
\boxed{
\text{context-sensitive intervention}
\rightarrow
\text{consumer expansion}
\rightarrow
\text{path completion}
\rightarrow
\text{relational gluing}
\rightarrow
\text{intersectional preservation}
\rightarrow
\text{refined practice}
}
]

All ten records remain source claims:

[
\operatorname{SourceClaim}_i
\neq
\operatorname{CrossPaperTheorem}
\neq
\operatorname{EmpiricalESDEffect}.
]

The aggregate therefore preserves the corrected status:

[
\operatorname{FormalCorrespondence}=\text{machine checked},
]

while keeping physical, psychological and causal interpretations separately gated.
