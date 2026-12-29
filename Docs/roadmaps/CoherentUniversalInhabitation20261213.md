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

## Philosophy-welded existential completion (2026-12-13)

New owner: `DASHI/Philosophy/CoherentExistentialCompletionExact.agda`.
First source implementation 206bf7643b4339d7d23c33450232f02dcacdf9d0;
general cycle lower bound 2def9f5bb4e7ee4acef127bea8d1d2701b4a740e.
Exact UTC commit times not independently retrieved in this turn.
Read the actual prior owners at 9f1bbba7f0c11f1bff65991bdb8cb3855984398b:
ProcessOntology, ClosureKinds, PolyphonicRelation, MarkedRelationalExtension,
RepairCalculus, RepairAdmissibility, TopologyChangeCriteria, InterpretiveResidual,
JustifiedRefusal, DialecticalMaterialRevisionExact,
HegelDialecticPrimarySourceBoundaryExact, BadiouVoidCountAsOneBoundaryExact,
TrialecticProductiveJoinDescentExact, TrialecticSetEffectiveDescentExact,
ConditionalPredicationTrialecticAcquisitionExact, and
Docs/PhilosophyCompletionGluingCrossPollination20261204.md.

Retain the latter ledger's explicit source layers: Hegel, Science of Logic,
Doctrine of Essence, Contradiction §§955–959 (existing transcription); Žižek,
The Parallax View (MIT Press, 2006, https://mitpress.mit.edu/9780262512688/the-parallax-view/);
Badiou, Being and Event, translated by Oliver Feltham (Continuum, 2005,
ISBN 9780826458315); Akalaṅka's conditional predication as analysed by Shree
Nahata, DOI 10.1007/s10781-024-09575-7. The Greek/Indian/Islamic historical
comparisons, original nongin genealogy and JMD/meta-introspector contributions
remain separately attributed in that ledger. No formal theorem is imputed
to historical philosophers; natural maps, retracts and disjoint unions are
standard mathematics.

### Exact constructive theorem surface

For same-context, same-arrow diagrams D and E, a faithful extension consists
of pointwise injective maps i_c commuting with all original edge transports.
This preserves the original data and their internal relations; it does not
assert existential conservativity.

- A natural reopening r:E→D transports every E-section to a D-section.
  Therefore if D is uninhabited and E inhabited, no such reopening can exist.
  Pointwise retractions are a weaker condition and are not ruled out.
- If c reaches every context and an E-section has a value in the image of i_c,
  transporting its old preimage along chosen paths constructs a D-section.
  Injectivity cancels the embedding in every compatibility equation.
  Thus if D is uninhabited, the E-section must have a genuinely new value at
  every such c. For the directed three-cycle, this forces at least one new
  inhabitant in EVERY fibre, not merely one somewhere.
- The binary→ternary cycle attains that cardinal lower bound with one new
  neutral value per fibre. It preserves both old signs and all old transports.
  It is minimal by new values per fibre within this precise comparison class,
  not necessarily by arbitrary topology changes, computational costs, or
  empirical meaning.
- Conversely, freely adjoining a disjoint fixed point to every fibre gives
  any diagram a section. This establishes why new inhabitation alone is a
  vacuous criterion for productive synthesis without a domain-specific
  admissibility rule. The formal example uses unit admissibility evidence
  and explicitly retains the original formal obstruction; no stronger claim.
- Direct reuse: Badiou count-as-one collision rules out a decoder recovering
  fine multiplicity; the existing conditional-predication owner proves that
  the actual same-edge/different-face pair cannot answer a face query until
  its residual coordinate is retained. ClosureKinds and PolyphonicRelation
  preserve provisional grammar-relative closure and no compulsory final unity.

A completion of a genuinely uninhabited diagram changes its realizability
question. A conservative auxiliary-variable lift of the same decision problem
must instead retain old existential equivalence and cannot do this. Preserve
this distinction in P vs NP, YM, physical and ontological consumers.
A new grammar cannot retroactively invalidate an old impossibility proof.

### Actual local Python finite verification

Original signs embedded as 0,1, and transport id,id,swap on them.
All arbitrary extensions on the extra values were exhaustively enumerated:

```python
from itertools import product
def maps(m,n,flip=False):
    return [(1,0)+t if flip else (0,1)+t
            for t in product(range(n),repeat=m-2)]
for n in range(2,5):
    total=inhabited=solutions=0
    for p,q,r in product(maps(n,n),maps(n,n),maps(n,n,True)):
        total+=1
        s=[(x,p[x],q[p[x]]) for x in range(n) if r[q[p[x]]]==x]
        assert all(min(t)>=2 for t in s)
        inhabited+=bool(s)
        solutions+=len(s)
    assert (total,inhabited,solutions)=={
        2:(1,0,0),3:(27,1,1),4:(4096,508,512)}[n]
for a,b,c in product((2,3),repeat=3):
    count=0
    for p,q,r in product(maps(a,b),maps(b,c),maps(c,a,True)):
        s=[(x,y,z) for x,y,z in product(range(a),range(b),range(c))
           if p[x]==y and q[y]==z and r[z]==x]
        assert all(min(t)>=2 for t in s)
        count+=len(s)
    assert count==int((a,b,c)==(3,3,3))
for t in product((0,1),repeat=3):
    reopens=[(0,1,x) for x in t]
    new=((0,1,2),(0,1,2),(1,0,2))
    old=((0,1),(0,1),(1,0))
    assert not all(old[i][reopens[i][x]]==
                   reopens[(i+1)%3][new[i][x]]
                   for i in range(3) for x in range(3))
```

Uniform sizes: 4,124 diagrams, 509 inhabited, 513 sections.
Nonuniform 2/3-size sweep: 52 diagrams, one coherent assignment (all size
three; includes 28 diagrams already in uniform sweep). Eight pointwise
retractions of ternary into binary, zero natural retractions. Previous
1,296 permutation-diagram retained-core test also re-executed successfully.
Agda absent on PATH; no manual CI, no claim of generic kernel acceptance.

### Open

- [ ] Local Agda acceptance of the exact branch head.
- [ ] Domain-authorized productive completion, beyond freely adjoined point.
- [ ] Realize the existing Trialectic reflection/synthesis and full pants
      seam as admissible completion instances, retaining directed residuals
      and the independent triadic face.
- [ ] Explicit comparison class and costs for broader minimality; preserve
      observer questions, provenance, refusal and genuine non-descent.
- [ ] Distinguish actual transition-system change from topology change using
      the existing TopologyChangeCriteria witnesses.

## Source-grounded retained-packet completion

See [analytical owner and exact controls](CoherentRetainedPacketCompletion20261213.md) and
`DASHI/Reasoning/CoherentRetainedPacketExact.agda`. Entry d1c933e635fe06a0a089148fa61554bc87380b82.
The neutral binary/ternary extension is now backed by a direct-image membership
certificate retaining both original constituents, not unit evidence alone.
Generic coherent packets, one-step pruning preservation, stable-packet extraction,
no coherent selector and no packet on the original lossy counterexample are
source-written. Candidate-relative jointly separating returns generalize the
individual injective return condition. For finite explicit strongly connected
deterministic diagrams, greatest-packet pruning, restricted bijectivity and
minimal lifted components give a source-grounded one-new-value-per-fibre
completion when a compound survives but no atomic section exists. 22,387 finite
diagram controls PASS; exact checker blob d51fdc8024b53678a4b13b455cf8af257e533d39.
The existing philosophy completion lower bound and no-natural-reopening theorem
are consumed, not duplicated. Kernel, domain-authorized 369/pants evidence,
topology and native integration remain open. No atomic satisfiability or physical
promotion from a compound.

## Generated relational completion — follow-on owner

See [GeneratedRelationalCompletion20261213](GeneratedRelationalCompletion20261213.md) for the surrogate-only theorem, source-supported generation invariant, actual native reflection/synthesis history and philosophical/cultural attribution and acceptance ledger. This extends the retained-packet work rather than replacing it. Domain-specific same-object seam/face weld and nontrivial authorization remain open; finite reference checks are not Agda kernel acceptance.

## Zeta commuting-square relational completion

[Source and proof ledger](ZetaRetainedRelationalPacket20261213.md); new DASHI/Reasoning/ZetaRetainedPacketExact.agda. Original phaseTraceSquare, tagged zero/unit and retained packet reused. C2 pair vs C3 regular packet, exact DC/complex harmonic reconstruction with scalar-zero count, diagonal and independent face cosets, annihilator Fourier decoder. 16 supports, 6561 multiplicities, 512 relations, mixed face controls PASS; matched script 0d4dde750265ea552eed690ed8d01c8afc259ce6. Agda source only; no native/pants or physical promotion. Generated relational and situated source witnesses preserved.

## Collective face reopening

[Proof and receipt](ZetaCollectiveFaceReopening20261213.md): exact marginal Fourier support, 27=1+6+12+8, signed tensor residual and eight-anchor reopening, twelve Latin-square packets and closed seam nonnegative obstruction. Source-written actual C3Phase rational line-fill roundtrip and separation in DASHI/Reasoning/ZetaFaceReopeningExact.agda; 5944 exact checks plus finite exhaustive controls, executed blob 80cc582e1ce999c25276a2a70e549e031b1ddfcb. General finite theory analytical; kernel and domain seam admission open. Preserves all previous philosophy and spectral owners.


## Reconciled controlling status — nongin native completion

The previous open lists above are historical, not the current acceptance gate.
See [reconciled native completion proof and acceptance roadmap](NonginNativeCompletionReconciled20261213.md), including [kinship composition](NonginKinshipComposition20261213.md), [retained stage seam](NonginRetainedCompletionSeam20261213.md), [spectral politics of difference](SpectralPoliticsOfDifference20261213.md), and the application-specific [ESD spectral audit](DigitalESDSpectralDifferentiatedUniversality20261213.md).

Least grammar closure and the least reversible root-generated packet are now source-written on the original owners. The actual second-couple graph produces a C3 holonomy obstruction and full generated packet. Native reflection/synthesis, attached face, productive trialectic state and five-coordinate interface are now welded through an actual compatible section, including the existing NativeEncounter and NativeHistory constructors. The domain projection/authority and general arbitrary topology obligations remain independent; kernel acceptance remains open. Executed local finite controls are recorded in the reconciled roadmap; no new Clay claim.
