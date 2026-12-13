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

## Retained-core extension (2026-12-13)

Source commit 4d0c8740a02eea7a5781bf429aea322965780f45.
For root r, define K_r = {(x, proof) : F(r) | T_p x = x for all admitted
closed paths p at r}. Every coherent section restricts to K_r.

**Exact converse:** supply an outgoing path p_c:r→c and return path
q_c:c→r at each context, and injectivity of T_(q_c). If x belongs to K_r,
then for parallel paths p,p' from r to c their compositions with q_c
both fix x. Return cancellation gives T_p x = T_p' x. The previous
root-agreement construction restores a global section, whose root is x.
The two round trips preserve root and contextual values. Equality of proof
fields is not asserted. Reversibility is sufficient, but stronger than
necessary. Connectedness without injective return is insufficient.

**Finite chord criterion:** with normalized root return (or its supplied
fixed-point equation), it suffices to check the chosen outward/return
loop for each context and the rooted edge loop for each arrow. Return
cancellation gives edge compatibility. The restored section retains x,
so all other root loops fix x. For a reversible spanning tree with
canonical inverse returns, tree equations are automatic and only the
remaining chords need checking. No efficient representation or acquisition
bound is implied. The kernel is a fixed set, not necessarily a linear
subspace or a singleton.

**Lossy negative control:** singleton root, binary leaf, two arrows sending
the root to distinct leaf values, and a constant return. Every root loop
fixes the root; no coherent section exists. The formal witness and
contradiction are source-written in the same owner. This separates
observer projection from invertible relational transport.

### Executed local finite tests

Re-executed the original binary/ternary tests in this turn. Both passed.
Additionally ran the following exhaustive Python control (no CI):

```python
from itertools import permutations, product
A = range(3)
P = list(permutations(A))
hist = {}
for p,q,u,v in product(P,repeat=4):
    pi = tuple(p.index(x) for x in A)
    qi = tuple(q.index(x) for x in A)
    core = [x for x in A
            if qi[u[p[x]]] == x and pi[v[q[x]]] == x]
    sols = [(a,b,c) for a,b,c in product(A,repeat=3)
            if p[a]==b and q[a]==c and u[b]==c and v[c]==b]
    assert sols == [(x,p[x],q[x]) for x in core]
    q2 = tuple(u[p[x]] for x in A)
    q2i = tuple(q2.index(x) for x in A)
    core2 = [x for x in A
             if q2i[q[x]]==x and pi[v[q2[x]]]==x]
    assert core2 == core
    hist[len(core)] = hist.get(len(core),0)+1
assert hist == {3:36,1:324,0:936}
assert not [(a,b) for a,b in product([0],[0,1]) if b==0 and b==1]
```

1,296 diagrams; 34,992 vertex assignments; 3,888 root candidates;
432 admitted roots. Core sizes: 0 in 936 diagrams, 1 in 324 diagrams,
3 in 36 diagrams. Two different spanning path families produce exactly
the same retained root set in all cases. These finite examples do not
constitute generic Agda kernel acceptance. The executable is absent
in the current environment (command -v agda returned no path).

### Remaining

- [x] Source-write retained core restriction, restoration and value round trips.
- [x] Source-write finite rooted-edge sufficiency and necessity.
- [x] Explicit lossy return counterexample.
- [x] Exhaustive reversible ternary permutation and alternate-tree tests.
- [ ] Agda type-check of exact head.
- [ ] General finite enumeration owner / constructive acquisition cost.
- [ ] Domain-specific 369, pants and observer instances with explicit interfaces.
