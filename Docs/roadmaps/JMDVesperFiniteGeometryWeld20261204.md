# JMD Vesper finite geometry weld — 2026-12-04

Original source: James Michael DuPont, [vesper-studio @ 820c230bc729a892d69abdd79eb7018f41dba361](https://github.com/meta-introspector/vesper-studio/tree/820c230bc729a892d69abdd79eb7018f41dba361/examples/supersingular). The extracted fixture contains only the mathematical observations from visual-proof-v2, qualia-construction and isogenie-graph; the verifier is independent DASHI work. Classical Legendre, Deuring/Hasse, Frobenius and Vélu mathematics are not attributed to either project as discoveries.

Continue the existing Weierstrass PR #1570 (and Lean #129), do not reimplement it. The original ramified nine-point owner concerns characteristic-three coordinates, not the characteristic-31 two-isogeny. The existing OggSSPFiniteFieldBracketExact and JMDFrobeniusThreeTateTraceCrossPollinationExact explicitly forbid same-object recognition from matching counts. This cut supplies the actual finite field and maps.

## Mathematical quotient and reverse fibres

For odd p>3 put n=(p-1)/2 and H(t)=sum binomial(n,k)^2 t^k. By the classical Legendre Hasse criterion its roots are the supersingular parameters. The projection is j(t)=256(1-t+t^2)^3/[t^2(1-t)^2]. For t,u not 0 or 1 the cross-multiplied difference, after cancelling 256, factors as

    t^2(1-t)^2(1-u+u^2)^3 - u^2(1-u)^2(1-t+t^2)^3
    = -(u-t)(u-(1-t))(t*u-1)((1-t)*u-1)
         ((t-1)*u-t)(t*u-(t-1)).

This elementary polynomial identity (expand both sides) supplies both directions of the S3 orbit quotient over any field of characteristic >3, including coincident roots at exceptional j. Frobenius commutes with all rational expressions over F_p; it fixes exactly the base field. For the chosen irreducible quadratic basis u^2=d with d nonsquare, conjugation is (a,b)->(a,-b). The source's undeclared extension basis is not identified with this chosen basis; only rational values and orbit counts are compared.

For each of the three nonzero two-torsion roots r in {0,1,t}, translate x by r to obtain y^2=x^3+A*x^2+B*x, A=3r-1-t, B=3r^2-2(1+t)r+t. The standard two-isogeny quotient has A'=-2A, B'=A^2-4B. Its j is 256(A'^2-3B')^3/(B'^2(A'^2-4B')). Keep one arrow per kernel, including loops and repeated targets. Compare outgoing target multisets across every representative of each j fibre. The drawing is an undirected projection, not an oriented kernel certificate.

## Executed finite cut

Run locally (Node, no dependencies): node scripts/check_jmd_vesper_finite.mjs

18/18 p>3 visual cases agree in root count, vertex count, rational identities and completeness flags. Every enumerated fibre reopens as exactly its S3 orbit. Every source representative produces the same kernel-target multiset; every directed target is supersingular and Frobenius transports the multiset. Characteristics 2 and 3 are excluded from this algorithm.

Graph comparison under an explicitly chosen max of the two directed multiplicities (not assumed to be JMD's convention):
- p=5: 1 compatible vertex labellings
- p=7: 1 compatible vertex labellings
- p=11: 1 compatible vertex labellings
- p=13: 1 compatible vertex labellings
- p=17: 1 compatible vertex labellings
- p=19: 1 compatible vertex labellings
- p=23: 1 compatible vertex labellings
- p=29: 1 compatible vertex labellings
- p=31: 1 compatible vertex labellings
- p=37: 2 compatible vertex labellings
- p=41: 1 compatible vertex labellings
- p=47: 1 compatible vertex labellings
- p=59: 1 compatible vertex labellings
- p=71: 1 compatible vertex labellings
A zero is a discrepancy under this projection convention, not proof that the original schematic has no other interpretation. Retain original drawing and actual directed graph separately.

Qualia: exact original circles and all 16 source fibre rows checked. On E:y^2=x^3-x over F31, T=(1,0), the original map X=x+2/(x-1), Y=y(1-2/(x-1)^2) maps to E':Y^2=X^3+20X+17, with O,T mapped to O. All 32 source and 32 target rational points enumerated, image 16; all 1024 ordered additions verified. The finite image is not the geometric image over the algebraic closure. Vélu's general theorem, not finite testing, gives separability, degree and geometric kernel. Circle equations have no F31 intersection and split over F31(sqrt(3)); do not equate real sqrt(3) with the formal root.

## Remaining formal admission / next cuts

- Kernel-check the general field polynomial identity and Hasse criterion, and actual geometric isogeny degree/kernel in the appropriate Lean elliptic owner. No new Agda kernel proof is claimed.
- Recover source extension basis and graph convention; preserve multiple edges and stabilizers, not only drawing colors.
- Separate characteristics 2/3; exact CM balance and 72x72 arithmetic scenes; certified forward Vesper projection and reverse mathematical recovery (not arbitrary JS inversion). Existing Weierstrass uniformization frontier unchanged.
- No CI. The same pure verifier function was executed in the authoring JS runtime; the committed Node wrapper has not been executed from a checked-out blob.

## Monster acquisition follow-up

See [Y443 / p-adic / Hyperfabric adaptive acquisition](JMDMonsterAdaptiveAcquisition20261210.md) for the independently replayed original Monster workload and continuation/clock boundary.
