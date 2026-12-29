# Alice Brown tranche 4 — ten-source formalisation report

**Branch:** `codex/alice-brown-tranche1-ten-formalisation-20261229`  
**Scope:** eight remaining journal articles in the CV sequence, followed by the two most recent book chapters.

## Formal spine

Each source has a domain (X_i), observation (O_i:X_i\to Y_i), admissibility gate (operatorname{Adm}_i), and source-local transformation (T_i):

[
x\xrightarrow{O_i}\text{evidence}
\xrightarrow{\operatorname{Adm}_i}\text{admissible interpretation}
\xrightarrow{T_i}\text{refined practice}.
]

The exact same-object/intertwiner spine remains:

[
\iota\circ\rho_{369}(g)=\rho_M(g)\circ\iota.
]

## Ten records

| # | Source | Formal operation | Prior-art anchor |
|---:|---|---|---|
| 1 | O'Connor & Brown (2013), fear and independent physical activity | Situated relational regulator | Ecology/context |
| 2 | Inglis & Brown (2013), professional-development realisation | Transfer path and implementation residual | Ecology/context |
| 3 | Brown et al. (2010), international teachers | Cross-context translation and boundary crossing | Student voice/agency |
| 4 | Brown & Reushle (2010), people, pedagogy and connection | Relational connection condition | Ecology/context |
| 5 | Dashwood et al. (2009), student perspectives on scholarship | Student observer and epistemic contribution | Student voice/agency |
| 6 | Dashwood et al. (2008), transnational pedagogy | Policy-to-practice path | OEF |
| 7 | Brown & Danaher (2008), collaborative practicum learning | Stakeholder boundary negotiation | Student voice/agency |
| 8 | Brown (2008), child protection understandings | Professional-role formation | Ecology/context |
| 9 | Bergdahl, Bond & Brown (2025), sociocultural engagement chapter | Synthesis of interacting engagement conditions | OEF |
| 10 | Brown (2024), online engagement handbook chapter | Structured synthesis and practice lens | OEF |

## Formal operations

### Situated regulation

[
R_f:X\to Y_f
]

records family- or participant-situated interpretation. The non-promotion condition is:

[
R_f(x)=r
\not\Rightarrow
\operatorname{UniversalBehaviour}(x).
]

### Professional-development transfer

[
p_0\to p_1\to p_2\to p_3
]

represents attendance, interpretation, application and sustained practice.

[
\operatorname{Attendance}(p_0)
\not\Rightarrow
\operatorname{Transfer}(p_3).
]

Transfer requires a complete admissible path.

### Cross-context translation

For source context (C_1) and target context (C_2):

[
\tau_{C_1\to C_2}:X_{C_1}\to X_{C_2}.
]

Admissibility requires:

[
\operatorname{Adm}(\tau)
\Longrightarrow
\operatorname{ContextPreserved}(C_1,C_2).
]

### Relational connection

[
\operatorname{Connect}:P\times P\to Y
]

is a relational operation, not a scalar property of either participant alone:

[
\operatorname{Connect}(p_1,p_2)
\neq
\operatorname{Connect}(p_1)
+
\operatorname{Connect}(p_2).
]

### Student perspectives

Let (O_R) be researcher observation and (O_S) student observation:

[
O_R(x)=O_R(y)
\not\Rightarrow
O_S(x)=O_S(y).
]

Student perspective can therefore reduce the residual of the researcher-only consumer.

### Policy-to-practice translation

[
q_0\to q_1\to q_2
]

represents policy, institutional interpretation and enacted pedagogy.

[
q_0\not\Rightarrow q_2
]

without an admissible translation path.

### Stakeholder negotiation

A practicum gluing is admissible only when the relevant boundary observations agree:

[
O_{mathrm{student}}|_B
=
O_{mathrm{mentor}}|_B
=
O_{mathrm{institution}}|_B.
]

Otherwise the mismatch is a stakeholder residual:

[
R_B
=
O_{mathrm{student}}|_B
-
O_{mathrm{mentor}}|_B.
]

### Professional-role formation

[
u_0\to u_1\to u_2
]

represents initial understanding, professional interpretation and enacted role.

[
\operatorname{Understanding}(u_1)
\not\Rightarrow
\operatorname{Competence}(u_2).
]

### Sociocultural synthesis

The chapter-level synthesis retains interacting influences:

[
E_{mathrm{joint}}(x)
\neq
\sum_i E_i(x)
]

when sociocultural factors are non-separable.

### Handbook synthesis

A synthesis map is:

[
H:\mathcal P(\text{literature})\to\text{organised practice guidance}.
]

The boundary is:

[
H(L)
\not\Rightarrow
\operatorname{CausalValidation}(L).
]

## Aggregate result

Tranche 4 extends the research program through:

[
\boxed{
\text{situated experience}
\rightarrow
\text{context translation}
\rightarrow
\text{stakeholder negotiation}
\rightarrow
\text{professional formation}
\rightarrow
\text{sociocultural synthesis}.
}
]

All ten records retain:

[
\operatorname{SourceClaim}_i
\neq
\operatorname{CrossPaperTheorem}
\neq
\operatorname{EmpiricalESDEffect}.
]

The tranche adds historical and methodological depth without collapsing journal articles, conceptual chapters and synthesis outputs into one evidentiary class.
