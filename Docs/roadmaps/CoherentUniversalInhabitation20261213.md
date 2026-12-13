# Coherent Universal Inhabitation (2026-12-13)

## Scope and provenance

DASHI extension of `DASHI.Reasoning.TypedHyperfabricCore`, inspected at
9f1bbba7f0c11f1bff65991bdb8cb3855984398b, alongside
`TypedHyperfabricPantsGluingBridgeExact` and `DASHI.Sheaf.GlobalAmbiguityBoundary`.
The core credits Iulia Duta, Giulia Cassarà, Fabrizio Silvestri and Pietro Liò,
"Sheaf Hypergraph Networks", arXiv:2309.17116,
https://doi.org/10.48550/arXiv.2309.17116, for the stalk/restriction pattern.
The new bridge and controls are DASHI constructions, not results of that paper.
Global sections and path independence are standard mathematical concepts;
no priority claim is made for them.

First source implementation: deb255c8a56d998a4951d240c37f9eec93e56a03.
General transport closure: fa20be60131447fb6a4e241dd97029146934751b.
Git timestamps were not returned by the available commit metadata interface;
no exact UTC timestamp is invented. Source implementation is distinct from
kernel acceptance.

## Definition and theorem boundaries

For admitted contexts c and directed arrows a:c→d, let F(c) be the realization
type and T_a:F(c)→F(d) the supplied transport. Universal existence within this
diagram is a witness s_c:F(c) and equations T_a(s_c)=s_d for every arrow.
For a presheaf use reversed arrows and provide functorial laws separately.

The owner `DASHI/Reasoning/CoherentUniversalInhabitationExact.agda` provides:

- Pointwise inhabitation follows constructively from coherent inhabitation.
- Set-valued diagrams embed into the existing TypedHyperfabric: one edge per
  arrow, source restriction by transport, target restriction by identity.
  Both witness conversions preserve vertex and edge values; not receipt strings
  or equality of proof objects.
- Every coherent witness is fixed by every admitted closed walk.
- A single admitted closed walk without fixed points refutes coherent
  inhabitation.
- For a supplied root-to-context path family, a root witness whose transport
  agrees along all parallel paths constructs a coherent witness, retaining
  that root value. Conversely every coherent witness has this path agreement.
  Reachability and agreement are obligations, not consequences of the graph.
- The binary triangle has inhabited fibres and reversible pairwise matching,
  but no global section. The ternary extension admits exactly the neutral
  vertex assignment. Neutrality is not automatically productive synthesis.
- Necessity is separately quantified over a supplied family of models.

The root criterion is a geometric acquisition target, not a bound on the
complexity of finding a witness. No physical, ontological or Clay theorem
is promoted. Pants gluing still requires the existing full InterfaceMatch
certificate; the bridge does not assert that a seam certificate rewrites
the fabric or proves descent.

## Finite executable controls

Executed using local Python, not CI. This reproduces the finite assignment
and hyperfabric bridge checks:

```python
from itertools import product
for alphabet in ((-1,1),(-1,0,1)):
    maps = (lambda x:x, lambda x:x, lambda x:-x)
    matches = [[(a,b) for a,b in product(alphabet,repeat=2) if f(a)==b]
               for f in maps]
    assert all(len(m)==len(alphabet) for m in matches)
    assert all(f(f(x))==x for f in maps for x in alphabet)
    solutions = [(a,b,c) for a,b,c in product(alphabet,repeat=3)
                 if a==b and b==c and -c==a]
    assert solutions == ([(0,0,0)] if 0 in alphabet else [])
    sections = [(a,b,c,eab,ebc,eca)
                for a,b,c,eab,ebc,eca in product(alphabet,repeat=6)
                if a==eab==b and b==ebc==c and -c==eca==a]
    assert sections == [(a,b,c,b,c,a) for a,b,c in solutions]
```

Binary: 8 vertex assignments, 64 full assignments, no section.
Ternary: 27 vertex assignments, 729 full assignments, exactly one section.
All edge matches and reversals verified. These checks are not Agda kernel
verification of the generic proof. Agda is unavailable in the current
execution environment.

## Roadmap / acceptance

- [x] Define constructive universal witness and distinguish pointwise inhabitation.
- [x] Reuse typed hyperfabric via explicit two-way witness maps.
- [x] Source-write closed-walk obstruction and rooted path-independence proof.
- [x] Execute binary/ternary finite controls and bridge enumeration.
- [ ] Local Agda type-check of exact source head (no manual CI).
- [ ] Reuse the existing pants interface in a domain-specific seam instance,
      with full proposition/capacity/phase/wave/openness evidence.
- [ ] Domain-specific 369 transport and observational equivalence instances.
- [ ] Establish affordable acquisition where needed; not implied by existence.
