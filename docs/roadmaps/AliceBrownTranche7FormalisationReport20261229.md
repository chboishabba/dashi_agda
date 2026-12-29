# Alice Brown tranche 7 formalisation report — 29 December 2026

## Outcome

The next ten CV outputs after tranche 6 are now represented as source-local, machine-checkable records in
`DASHI/Biology/AliceBrownTranche7TenSourcesExact.agda`. The tranche preserves output kind rather than
flattening public articles, commissioned reports, scholarship reports, meta-analysis, practice tools and
project reports into a fictitious set of equivalent papers.

## Selected outputs

1. Brown & Fanshawe (2024), “To Nudge or To Badge ... that is the question?”
2. Brown & Lawrence (2023), “Solving the nudge-nag conundrum in on-line learning”
3. Brown & Lawrence (2023), “Five conditions to enhance on-line student engagement”
4. Galligan et al. (2019), “Using nudging and timely recordings of real-world application...”
5. Brown et al. (2018), “Addressing low levels of online learner engagement...”
6. Child, Youth and Family Alliance Ipswich and West Moreton (2014), *State of the Children and Young Persons’ Report*
7. Green et al. (2012), “(Re)Visioning teacher education pedagogy, context and assessment”
8. Brown (2010/2006), *The Winning Formula*
9. Brown et al. (2010), International SALT tool
10. Brown (2009), *South Burnett – Early movement and stimulation project*

## Formalisation in the prior-art vocabulary

The tranche uses the existing source-claim and prior-art interfaces:

[
operatorname{record}(s)=
(k_s,t_s,A_s,V_s,y_s,i_s,	au_s,kappa_s,partial_s,alpha_s,
operatorname{sourcePaperClaim},
egoperatorname{crossPaper})
]

where (k,t,A,V,y,i) preserve bibliographic identity, (	au) is the output kind,
(kappa) is the source-local contribution, (partial) is its boundary, and
(alpha) is the prior-art anchor. The final two fields are explicit firewalls: each row
registers a claim about its own source and rejects an unproved claim obtained by combining rows.

### 1. Admissibility and factors-through

For an admitted source consumer (C), the evidence path is:

[
s longmapsto E_s longmapsto
operatorname{Admissible}(E_s,alpha_s)
longmapsto C(E_s).
]

A downstream observation (O) is admissible only when it factors through the retained source
interface:

[
O=overline Ocirc pi_	au
quadLongleftrightarrowquad
pi_	au(x)=pi_	au(y)Rightarrow O(x)=O(y).
]

Here (pi_	au) retains the output kind. Therefore a public article, project report and practice tool
cannot be silently consumed as if they were the same kind of empirical paper.

### 2. Nudge / badge / nag branch

The first five outputs share a nudge-related path, but the records do not identify them:

[
	ext{nudge design}
	o
	ext{bounded intervention}
	o
	ext{observed engagement claim}
	o
	ext{practice translation}.
]

The admissible claim is source-local:

[
operatorname{NudgeClaim}(s)
Rightarrow
operatorname{EngagementEvidence}(s)
]

with no converse and no cross-source equality. “Badge” and “nag” remain distinct design alternatives:

[
operatorname{badge}
eqoperatorname{nudge}
eqoperatorname{nag},
]

unless a source-specific consumer proves the relevant equivalence on its admitted fibre. The project and
scholarship reports are not promoted to universal treatment effects.

### 3. Context-preserving community evidence

For the CYFA report and South Burnett project:

[
operatorname{Context}(s)=
(	ext{place},	ext{population},	ext{time},	ext{indicators},	ext{design}).
]

Their evidence is admissible only through that retained context:

[
pi_{mathrm{context}}(s)=pi_{mathrm{context}}(s')
Rightarrow
O(s)=O(s').
]

Thus local community evidence can enter a wider path without losing its locality:

[
	ext{local report}
	o
	ext{context-preserving interpretation}
	o
	ext{bounded practice question}.
]

This is the fibre-pulling move: pull the local fibre into the consumer’s domain before comparing it with another context.

### 4. Meta-analysis and sufficient consumer

The ECEC meta-analysis is treated as a higher-order consumer of heterogeneous sources:

[
M:prod_{jin J}E_j	o E_{mathrm{syn}},
qquad
M((E_j)_{jin J}) 
eq E_i.
]

A sufficient consumer must retain the heterogeneity that the synthesis depends on:

[
operatorname{Sufficient}(C)
iff
orall x,yin D,;
igl(orall a,;C(a)(x)=C(a)(y)igr)Rightarrow x=y
]

on the admitted domain (D). Any lost distinction is a residual, not a licence to assert sameness:

[
R_C=ker(C),qquad
xequiv_C yiff orall a,;C(a)(x)=C(a)(y).
]

### 5. Practice tools as zero-mode carriers

The Winning Formula and SALT tool are represented as operational carriers:

[
operatorname{tool}: 	ext{context}	o	ext{possible action/reflection}.
]

The zero mode is explicit:

[
Z_{mathrm{tool}}(x)=0
]

when a tool is present but no outcome has been observed. Tool availability is not outcome efficacy. The residual records the unobserved difference between intended action and realised effect.

### 6. Hyperfabric / balanced ternary / p-adic refinement

The tranche is placed in the existing hyperfabric without adding unsupported tuples:

[
mathcal H_0	omathcal H_1	omathcal H_2	omathcal H_3
]

for source, output-kind, context and consumer refinements. A 369 address may refine admissible provenance:

[
a=(d_1,ldots,d_n),quad d_iin{-1,0,+1},
qquad
operatorname{depth}(a,b)=
max{k:a_{1:k}=b_{1:k}}.
]

The balanced-ternary / (3^9) / Monster-intertwiner layer is an exact prior-art correspondence when invoked by the repository theorem:

[
iotacircho_{369}(g)=ho_M(g)circiota.
]

That exact correspondence does not by itself assert that a source-output coordinate is a physical metric, psychological metric, or analytic (3)-adic field. Those are separate admissibility gates.

### 7. Dialectical and commuting-square boundary

The nudge/badge/nag contrast is a dialectical design space; the community/meta-analysis/tool branches add a third and fourth perspective without collapsing them:

[
	ext{claim}leftrightarrow	ext{counterclaim}leftrightarrow	ext{context}
leftrightarrow	ext{consumer}.
]

The C3/zeta boundary remains:

[
[zeta,zeta^2,0 	ext{or} 1],
]

with the repository’s distinction between cyclotomic-(zeta_3) structure and Riemann-zeta claims preserved. No zeta, tetration or p-adic interpretation is promoted unless an existing theorem supplies the bridge.

## Machine-checkable boundary

The aggregate asserts:

- exactly ten source records;
- every row registers `Development.sourcePaperClaim`;
- every row carries a prior-art anchor;
- every row rejects cross-paper promotion;
- output kind is retained as a typed field.

This is formalisation of the tranche, not a claim that the ten outputs form one causal theory or that the promotion impact follows automatically. Original source authorship remains with the listed authors; the repository records the Johl Brown / DASHI formalisation layer.
