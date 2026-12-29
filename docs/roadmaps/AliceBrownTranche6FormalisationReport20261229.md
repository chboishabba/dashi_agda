# Alice Brown tranche 6 — ten-output formalisation report

**Branch:** `codex/alice-brown-tranche1-ten-formalisation-20261229`  
**Scope:** the remaining 2007 book chapter followed by unprocessed books, report and public-scholarship outputs. Output types are explicitly preserved.

## Formal spine

[
x\xrightarrow{O_i}\text{evidence}
\xrightarrow{\operatorname{Adm}_i}\text{admissible interpretation}
\xrightarrow{T_i}\text{refined practice}.
]

The established exact correspondence/intertwiner remains:

[
\iota\circ\rho_{369}(g)=\rho_M(g)\circ\iota.
]

## Ten records

| # | Source | Output type | Formal operation |
|---:|---|---|---|
| 1 | Cognitive, social and teacher presence | Book chapter | Interacting presence observers |
| 2 | HERDSA Guide: Enhancing Online Engagement | Authored guide | Research-to-practice translation |
| 3 | Respectful research with and about young families | Authored monograph | Relational and ethical observation |
| 4 | Producing pedagogy | Authored book | Multi-source pedagogical synthesis |
| 5 | Kids with more Zip (2010 edition) | Authored resource | Practice support with outcome boundary |
| 6 | Kids with more Zip (2008 edition) | Authored resource | Edition lineage preservation |
| 7 | eKindy final report | Research report | Evaluation and capacity-building path |
| 8 | Public article on moving beyond in-person lectures | Public scholarship | Research-informed public translation |
| 9 | Public article on underrepresented students | Public scholarship | Equity-sensitive engagement translation |
| 10 | Public article on learning analytics | Public scholarship | Analytics-to-intervention governance |

## Formal operations

### Presence

[
O_{mathrm{presence}}(x)
=
igl(
O_{mathrm{cognitive}}(x),
O_{mathrm{social}}(x),
O_{mathrm{teacher}}(x)
igr).
]

The three observations interact, but:

[
O_{mathrm{presence}}(x)
\not\Rightarrow
\operatorname{Community}(x)
]

without a relational and contextual evidence path.

### Research-to-practice translation

[
\tau:
\operatorname{ResearchEvidence}
\to
\operatorname{PracticeGuidance}.
]

The guide is admissible as translation when:

[
\operatorname{Adm}(\tau)
\Longrightarrow
\operatorname{SourceTraceability}
\land
\operatorname{ContextFit}
\land
\operatorname{Actionability}.
]

A guide is not itself a universal efficacy result.

### Respectful research

Let:

[
O_{mathrm{relational}}:
X_{families}\to Y
]

retain participant, place, relationship and responsibility.

The key condition is:

[
O_{mathrm{relational}}(x)
\neq
O_{mathrm{extractive}}(x)
]

whenever extraction discards the context needed for interpretation.

### Book-level synthesis

For source families (S_1,ldots,S_n):

[
H(S_1,ldots,S_n)
\to
\operatorname{Synthesis}.
]

The synthesis operator does not imply:

[
H(S_1,ldots,S_n)
=
S_1
=
\cdots
=
S_n.
]

It preserves source distinctions while making their relations available.

### Practice resources

A resource transformation is:

[
R:
\operatorname{Evidence}
\to
\operatorname{PracticeAid}.
]

The boundary is:

[
R(e)
\not\Rightarrow
\operatorname{UniversalOutcome}(e).
]

The two Kids with more Zip editions are also linked by lineage:

[
R_{2008}
\xrightarrow{\operatorname{Revision}}
R_{2010},
]

not treated as two independent evidence claims.

### Research report

[
e_0\to e_1\to e_2\to e_3
]

represents evaluation question, implementation, observed evidence and reported outcome.

A final report is bounded by:

[
\operatorname{Design}
\land
\operatorname{Measures}
\land
\operatorname{Context}
\land
\operatorname{Implementation}.
]

### Public scholarship

[
\pi:
\operatorname{ScholarlyEvidence}
\to
\operatorname{PublicArgument}.
]

Public translation is admissible when:

[
\operatorname{Adm}(\pi)
\Longrightarrow
\operatorname{EvidenceTraceability}
\land
\operatorname{AudienceFit}
\land
\operatorname{NonOverclaiming}.
]

Public communication does not become a new empirical study merely through publication.

### Learning analytics intervention

Let:

[
A:X\to Y_A
]

be the analytics consumer, and:

[
I:Y_A\to X'
]

the intervention map.

The required governance composition is:

[
X
\xrightarrow{A}
Y_A
\xrightarrow{\operatorname{Gate}}
Y_A^{adm}
\xrightarrow{I}
X'.
]

The invalid shortcut is:

[
A(x)=a
\not\Rightarrow
\operatorname{MindState}(x)=a
\not\Rightarrow
I\text{ is automatically justified}.
]

## Aggregate result

Tranche 6 extends the research program through:

[
\boxed{
\text{presence}
\rightarrow
\text{ethical observation}
\rightarrow
\text{synthesis}
\rightarrow
\text{practice translation}
\rightarrow
\text{public communication}
\rightarrow
\text{governed intervention}.
}
]

All ten records preserve:

[
\operatorname{SourceClaim}_i
\neq
\operatorname{CrossPaperTheorem}
\neq
\operatorname{EmpiricalESDEffect}.
]

The output-type distinction is itself formalised:

[
\operatorname{BookChapter}
\neq
\operatorname{AuthoredBook}
\neq
\operatorname{ResearchReport}
\neq
\operatorname{PublicScholarship}.
]
