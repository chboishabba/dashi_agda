"""Exact finite controls for the shifted raw-separator direct mark bound.
No continuous Wilson integration or physical mass-gap computation.
"""
from fractions import Fraction as Q
from itertools import product

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# Actual four-dimensional base-plane separator, including shortened seams.
# Translation averages of arbitrary link-gradient energies are exact.
for sides,b in [((4,4,4,4),2),((5,5,5,5),2),((6,5,4,4),2),((7,6,6,6),3)]:
    pts=list(product(*(range(L) for L in sides)))
    planes=[set(range(0,L,b)) for L in sides]
    def retain(x,o):
        return any((xi-oi)%L in pl for xi,oi,L,pl in zip(x,o,sides,planes))
    n=len(pts)
    rho=1-Q(1)
    rest=Q(1)
    for L,pl in zip(sides,planes):
        rest*=1-Q(len(pl),L)
    rho=1-rest
    check(rho<=Q(8,b))
    # Enumerate every translated separator for several original bases.
    for x in pts[::max(1,n//23)]:
        check(Q(sum(retain(x,o) for o in pts),n)==rho)
    # A finite signed nonuniform gradient field on original links.
    # Translation covariance implies all offsets have the same count.
    for o in pts[::max(1,n//17)]:
        check(sum(retain(x,o) for x in pts)==n*rho)
    # Independently evaluate the full squared-gradient double sum on a
    # sparse inventory of bases and directions; signs and values vary.
    entries=[(x,i,Q((j+3*i)%11-5,7)**2) for j,x in enumerate(pts[::max(1,n//19)]) for i in range(4)]
    lhs=sum(sum(w for x,i,w in entries if retain(x,o)) for o in pts)/n
    check(lhs==rho*sum(w for x,i,w in entries))

# Bounded-incidence gradient synthesis, exact rational deterministic fixtures.
# Each mark is supported on a local three-link stencil; complex/real
# Hilbert-vector estimates follow from the same Cauchy-Schwarz inequality.
for N in (5,8,11):
    for a in range(7):
        alpha=[Q((i*3+a)%9-4,5) for i in range(N)]
        d={(e,l):Q((e+2*l+a)%11-5,3) for e in range(N) for l in (e,(e+1)%N,(e+2)%N)}
        for off in range(N):
            retained={(off+i)%N for i in range(0,N,3)}
            lhs=sum(sum(alpha[e]*d[e,l] for e in range(N) if (e,l) in d)**2 for l in retained)
            rhs=3*sum(alpha[e]**2*v**2 for (e,l),v in d.items() if l in retained)
            check(lhs<=rhs)
            for k in range(4):
                vec={l:Q((l+k)%5-2,4) for l in retained}
                direct=sum(vec[l]*sum(alpha[e]*d[e,l] for e in range(N) if (e,l) in d) for l in retained)
                check(direct**2<=lhs*sum(v*v for v in vec.values()))

# Exact finite normalized moving-mark split, with original exterior weights.
for w in product((1,2,4),repeat=4):
    # Two exterior fibres, two internal values per fibre. Swap exteriors.
    F=[Q(-2),Q(3),Q(1),Q(-4)]
    for e in (0,1):
        ix=[2*e,2*e+1]; jx=[2*(1-e),2*(1-e)+1]
        p=[Q(w[i],sum(w[l] for l in ix)) for i in ix]
        target=[Q(w[j],sum(w[l] for l in jx)) for j in jx]
        r=[t/u for t,u in zip(target,p)]
        initial=sum(p[k]*F[i] for k,i in enumerate(ix))
        final=sum(target[k]*F[j] for k,j in enumerate(jx))
        shape=sum(p[k]*(r[k]-1)*F[i] for k,i in enumerate(ix))
        direct=sum(p[k]*r[k]*(F[j]-F[i]) for k,(i,j) in enumerate(zip(ix,jx)))
        check(sum(u*v for u,v in zip(p,r))==1)
        check(final-initial==shape+direct)

# Exact moment exponent arithmetic for r_t = R_t/E[R_t|S].
for p in (1,2,4,8,16):
    check(Q(12*((2*p)*(2*p-1)+(-2*p)*(-2*p-1)),2*p)==48*p)
check(48*4+Q(12,4)==195)
print(f'{checks} exact assertions PASS')
