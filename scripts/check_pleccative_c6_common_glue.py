"""Selected punctured-27 -> actual Golay/Leech C6, original common E8 glue.

Run locally from repo root: python -m scripts.check_pleccative_c6_common_glue
Classical finite fields, PSL2(23), Golay and lattice theory credited separately.
This is a coordinate-index action, not a lattice-vector bijection or Monster lift.
"""
from itertools import product
from collections import Counter
from sympy import Matrix, eye, ilcm
from sympy.matrices.normalforms import hermite_normal_form as HNF
from scripts.check_x369_concrete_leech_golay_glue import golay, membership
from scripts.check_x369_three_e8_leech_common_glue import geometry, integer, vector, split, stitch

def integral(x):
    return all(v.q == 1 for v in x)

def matrix(p):
    return Matrix(24,24,lambda i,j:int(i==p[j]))

def intersection(a,b):
    dual=a.inv().T.row_join(b.inv().T)
    k=ilcm(*[v.q for v in dual])
    return HNF(integer(k*HNF(integer(k*dual)).inv().T))

def orbit(v,r,s):
    return [v,r(v),r(r(v)),s(v),r(s(v)),r(r(s(v)))]

def orbits(points,r,s):
    remaining=set(points); out=[]
    while remaining:
        o=orbit(min(remaining),r,s)
        assert len(set(o))==6 and set(o)<=remaining
        out.append(o); remaining-=set(o)
    return out

def certify():
    # Actual extended binary Golay code from the original generator owner.
    p=[0 if i==23 else 23 if i==22 else -pow(i+1,-1,23)%23 for i in range(24)]
    def qmap(x):
        if x==23: return -pow(2,-1,23)%23
        den=(-2*x-1)%23
        return (x+2)*pow(den,-1,23)%23 if den else 23
    q=[qmap(i) for i in range(24)]
    assert all(p[p[p[i]]]==i and p[i]!=i and q[q[i]]==i and q[i]!=i
               and p[q[i]]==q[p[i]] for i in range(24))
    code=golay()
    for perm in (p,q):
        assert all(sum(((x>>i)&1)<<perm[i] for i in range(24)) in code for x in code)
    P,Q=matrix(p),matrix(q)
    assert P**3==Q**2==eye(24) and P*Q==Q*P

    # Full raw ternary state: puncture exactly the three diagonal constants.
    points=[x for x in product(range(3),repeat=3) if len(set(x))>1]
    rot=lambda x:(x[2],x[0],x[1])
    neg=lambda x:tuple(-a%3 for a in x)
    src=orbits(points,rot,neg)
    dst=orbits(range(24),lambda i:p[i],lambda i:q[i])
    chart={x:i for a,b in zip(src,dst) for x,i in zip(a,b)}
    assert len(chart)==len(set(chart.values()))==24
    for x in points:
        assert chart[rot(x)]==p[chart[x]] and chart[neg(x)]==q[chart[x]]

    # Original actual common intersection and original distinct glues.
    _,I,Ii,sides=geometry()
    A,Ai,_,_=sides['three_e8']; B,Bi,_,_=sides['golay_leech']
    U=integer(Ai*I); V=integer(Bi*I)
    assert abs(U.det())==abs(V.det())==4096
    actors=[P**i*Q**j for j in range(2) for i in range(3)]
    for g in actors:
        assert g.T*g==eye(24)
        assert integral(Ii*g*I) and integral(Bi*g*B)
    assert all(not integral(Ai*g*A) for g in actors[1:])
    chambers=[g*A for g in actors]
    J=chambers[0]
    for C in chambers[1:]: J=intersection(J,C)
    assert abs(J.det()/A.det())==2048 and J!=I
    assert all(intersection(C,B)==I for C in chambers)
    assert abs(intersection(A,P*A).det()/A.det())==256
    assert abs(intersection(intersection(A,P*A),P**2*A).det()/A.det())==512

    # Actual Leech glue carry, not independent pointwise residues.
    for g in (P,Q):
        common_actor=integer(Ii*g*I)
        for j in range(24):
            x=vector(B[:,j]); c,r=split(x,'golay_leech')
            section=stitch((0,)*24,r,'golay_leech')
            carry,rp=split(vector(g*Matrix(section)),'golay_leech')
            cp=vector(common_actor*Matrix(c)+Matrix(carry))
            target=vector(g*Matrix(x))
            assert stitch(cp,rp,'golay_leech')==target and membership(target)

    # Odd-adic transport through common glue; no fixed integral A action.
    for n in range(1,7):
        modulus=3**n
        def modmat(x):
            return x.applyfunc(lambda a:int(a.p)*pow(int(a.q),-1,modulus)%modulus)
        T=modmat(V*U.inv()); Ti=modmat(U*V.inv())
        assert modmat(T*Ti)==modmat(Ti*T)==eye(24)
        assert modmat(B*T-A)==Matrix.zeros(24)
        for g in (P,Q):
            actA=modmat(Ai*g*A); actB=modmat(Bi*g*B)
            assert modmat(T*actA-actB*T)==Matrix.zeros(24)

    # Selected four-direction facet atlas: exact intersections of faces.
    verts=list(product(range(2),repeat=4)); fs=list(product(range(4),range(2)))
    counts=Counter()
    for f,g in product(fs,repeat=2):
        meet=[v for v in verts if v[f[0]]==f[1] and v[g[0]]==g[1]]
        assert len(meet)==(8 if f==g else 0 if f[0]==g[0] else 4)
        counts[len(meet)]+=1
    assert counts=={8:8,0:8,4:48}
    return dict(golay_words_per_actor=len(code), c6_orbits=len(src),
                punctured_label_checks=24, common_preserving_actors=6,
                distinct_e8_glue_chambers=6, chamber_intersection_index=2048,
                common_glue_index=4096, odd_adic_depths=6,
                leech_glue_basis_carry_checks=48, facet_overlap_counts=dict(counts),
                agda_kernel_checked=False)

if __name__=='__main__':
    print(certify())
