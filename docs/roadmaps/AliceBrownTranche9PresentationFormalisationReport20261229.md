# Alice Brown presentation corpus formalisation report — 29 December 2026

## Outcome

The CV’s distinct invited keynote, webinar, guest-presentation, professional-development and conference records have been formalised as twelve presentation objects. The repeated 2018 Townsville entry is preserved as one unique presentation record rather than counted twice.

## Formal model

A presentation is represented as:

[
p=(mathrm{title},mathrm{venue},mathrm{year},mathrm{kind},
mathrm{translation},mathrm{boundary},mathrm{anchor}).
]

The presentation layer is distinct from the publication layer:

[
mathrm{presentation}
eqmathrm{empirical paper}.
]

Its promotion value is therefore modelled through a separate path:

[
mathrm{research}
ightarrow
mathrm{translation}
ightarrow
mathrm{invitation}
ightarrow
mathrm{professional audience}.
]

Invitation is evidence of esteem or reach:

[
mathrm{invited}(p)Rightarrowmathrm{esteem evidence},
]

but not automatically evidence of changed practice or changed learner outcomes:

[
mathrm{invited}(p)
otRightarrow
mathrm{practice effect}.
]

The 2021 Healthy Kids record is especially useful because the CV supplies an audience count:

[
n_{mathrm{attendees}}=538.
]

That supports a reach claim. It does not, without follow-up evidence, support claims about learning, implementation or child outcomes.

## Promotion relevance

The presentation corpus strengthens three promotion pathways:

[
egin{aligned}
P_1&:	ext{research-to-practice translation},\
P_2&:	ext{sector esteem and invited leadership},\
P_3&:	ext{capacity-building reach}.
end{aligned}
]

It should therefore be crosswalked to promotion claims as influence and esteem evidence, with audience, invitation and outcome kept as separate fields.
