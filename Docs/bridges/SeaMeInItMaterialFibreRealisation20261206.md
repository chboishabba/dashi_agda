# SMII material-fibre realisation and consumer discrimination

Proof leads implementation leads run. This is a specialization of
CoarseFineRelativeFibreExact, ConsumerDescentMinimalObserverExact and the
original MeshMorphologySeamProtocol / SeaMeInItROMKernelFormalism owners.
It is not a competing generic geometry or receipt owner.

## Ordered material address and residual

On a nondegenerate oriented triangle (a,b,c), e=b-a, f=c-a,
n=(e cross f)/|e cross f|, the closed barycentric simplex has
w_i >= 0 and sum w_i=1. A material anchor is
q=a+w_1 e+w_2 f. The nearest closed-triangle anchor minimizes |p-q|:
the orthogonal plane projection if inside, otherwise the closest
of three clamped edge projections (the boundary comprises those edges).
Use a deterministic face-index tie-break for geometric acquisition only.

The local residual is r=p-q=u e+v f+h n, where
u=(|f|² (e.r)-(e.f)(f.r))/D,
v=(|e|² (f.r)-(e.f)(e.r))/D, h=n.r,
D=|e cross f|²>0.
The frame is a basis: e,f independent, n orthogonal and nonzero.
Therefore reopening q+u e+v f+h n=p in exact real arithmetic.
This is NOT a correspondence certificate: even a distant or semantically
wrong anchor can reopen perfectly. The distance |p-q| remains an independent
residual. Carry sample identity, ordered seam incidence and cut-side
identity; retain unresolved surface paths between faces. A segment between
two points of the same triangle remains in that triangle by convexity.

Under (a,b,c)->(a,c,b), e,f swap and n changes sign; w_1,w_2 and u,v
swap, h changes sign. Both anchor and lifted point remain identical, while
cut side flips. The Agda address/code involution and path reopening are
source-written in SeaMeInItMaterialFibreExact. General real-algebra kernel
formalization remains open. Fixed-point homogeneous weight codes are not
identified with floating-point normalized weights without numerical admission.

Under a shared material triangle deformation, transport the same coefficients
using its new e',f',n'. This is a declared local-frame model; preserving
normal displacement is a chosen engineering convention, not a physical
constitutive law. Equal ordered connectivity is necessary for that model but
not sufficient to establish identity, global injectivity or anatomy.

## Rigid/similarity-invariant shape discriminator

For a closed or open triangular surface with area A>0, use area-normalized
surface measure (not vertex density). For triangle a,b,c with area a_t,
s=a+b+c, its integrated first moment is a_t*s/3 and integrated second
moment is a_t*(s*s^T+a*a^T+b*b^T+c*c^T)/12, from the barycentric
simplex moments E[w_i²]=1/6 and E[w_i w_j]=1/12 for i≠j.
C = E[xx^T] - E[x]E[x]^T.

For a similarity x'=k R x+t, k>0 and R orthogonal (reflection allowed),
surface area scales k² and the normalized measure pushes forward exactly.
Thus C'=k² R C R^T. Eigenvalue ratios and tr(C²)/tr(C)² are unchanged
(for nonzero trace). Proof: tr(C')=k² tr(C), C'^2=k⁴ R C² R^T,
cyclic trace removes R. Unequal invariants exclude exact similarity,
but do not identify the responsible stage or quantify anatomical validity.
The signed volume/area^(3/2) is additionally invariant up to orientation
for a consistently oriented closed surface; do not infer physical volume
from arbitrary intersecting or misoriented triangles.

## Runtime and physical boundary

The SLR diagnostic must report same-frame reconstruction error separately
from surface distance, orientation/scale and shape, and unresolved seam paths.
No production promotion is derived from distance or successful reopening.
The next literal geometry weld is a shared source/material atlas or
certified registration with body-region labels, scale/pose transforms and
surface-path realization for both solve directions. Consumer-specific
bounds on ROM projection and joint material/contact/thermal design follow
on the same carrier. No physical, manufacture or deployment claim.
