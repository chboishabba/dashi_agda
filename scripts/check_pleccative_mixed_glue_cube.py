"""Actual binary common-glue quotient and mixed-prime C6 commuting cube.

Reuse the original concrete Golay Leech generators and the selected
three-E8 /sqrt(8) alignment. Classical CRT, Golay and lattice attribution
unchanged. No assertion of Golay-code/glue-module equality or global
integral E8-Leech isometry. Run locally from repository root.
"""
from collections import Counter
from itertools import permutations
from scripts.check_x369_concrete_leech_golay_glue import (
    generator_columns, membership, golay,
)

ZERO = (0,) * 24
P = tuple(0 if i == 23 else 23 if i == 22 else -pow(i+1, -1, 23)%23
          for i in range(24))

def qmap(i):
    if i == 23:
        return -pow(2, -1, 23)%23
    den = (-2*i-1)%23
    return (i+2)*pow(den, -1, 23)%23 if den else 23

Q = tuple(qmap(i) for i in range(24))

def act(x, p):
    y = [0]*24
    for i,j in enumerate(p):
        y[j] = x[i]
    return tuple(y)

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def scale(x,k):
    return tuple(k*a for a in x)

def mod(x,n):
    return tuple(a%n for a in x)

def signature(x):
    """Exact redundant F2 signature of B/I on actual Leech vectors.

    The original scaled E8 alignment uses [[2,2],[2,-2]] per pair.
    Its inverse gives the numerators (u+v,u-v) over 4. E8 membership
    requires those numerators all 0 or all 2 mod4 in each block and
    their sum 0 mod8. On B, all numerators are even and the sum is
    divisible by 4. The resulting 24 binary tests have rank twelve.
    """
    bits = []
    for k in range(0,24,8):
        w = []
        for j in range(k,k+8,2):
            w.extend((x[j]+x[j+1],x[j]-x[j+1]))
        assert w[0]%2==0 and all((z-w[0])%2==0 for z in w)
        assert sum(w)%4==0
        bits.extend(((z-w[0])//2)%2 for z in w[1:])
        bits.append((sum(w)//4)%2)
    return sum(b<<i for i,b in enumerate(bits))

def in_common(x):
    return membership(x) is not None and signature(x)==0

def in_scaled_common(x,k):
    return all(v%k==0 for v in x) and in_common(tuple(v//k for v in x))

def representatives():
    reps = {0:ZERO}
    basis = []
    for g in generator_columns():
        assert membership(g) is not None
        k = signature(g)
        if k not in reps:
            basis.append(g)
            for s,x in list(reps.items()):
                reps[s^k] = add(x,g)
    assert len(basis)==12 and len(reps)==4096
    return reps,basis

def lift3(y,n):
    # 8 Z^24 lies in the actual common lattice, and 8 is a unit mod n.
    return scale(mod(scale(y,pow(8,-1,n)),n),8)

def crt(x,y,a,n):
    """B/(2^a n I) -> B/(2^a I) x B/nB, inverse on representatives.
    n is a positive power of 3 greater than 1. x is a B representative;
    y is the ambient mod-n coordinate (B index is a power of two).
    """
    assert a>=0 and n>1 and n%2==1
    e = n*pow(n,-1,2**(a+1))
    return add(scale(x,e),scale(lift3(y,n),1-e))

def packet(a,b,x):
    n=3**b
    return a,b,crt(x,mod(x,n),a,n)

def edge(state,axis,g):
    a,b,x=state
    if axis==0:
        return packet(a-1,b,x)
    if axis==1:
        return packet(a,b-1,x)
    return packet(a,b,act(x,g))

def certify():
    code=golay()
    for p in (P,Q):
        assert all(sum(((x>>i)&1)<<p[i] for i in range(24)) in code for x in code)
    assert all(P[P[P[i]]]==i and Q[Q[i]]==i and P[Q[i]]==Q[P[i]]
               for i in range(24))
    reps,basis=representatives()
    # Kernel generators: twice each chosen lift, and every original
    # generator minus its chosen section. They generate ker(signature).
    kernel=[scale(g,2) for g in basis]
    kernel += [sub(g,reps[signature(g)]) for g in generator_columns()]
    for g in kernel:
        assert in_common(g)
        assert in_common(act(g,P)) and in_common(act(g,Q))
    maps=[{k:signature(act(x,p)) for k,x in reps.items()} for p in (P,Q)]
    p,q=maps
    carry_count=square_count=0
    def carry(k,g):
        gx=act(reps[k],g); r=signature(gx)
        return r,sub(gx,reps[r])
    for k in reps:
        assert p[p[p[k]]]==q[q[k]]==k and p[q[k]]==q[p[k]]
        rp,cp=carry(k,P); rq,cq=carry(k,Q)
        rpq,cpq=carry(rp,Q); rqp,cqp=carry(rq,P)
        assert in_common(cp) and in_common(cq)
        assert rpq==rqp and add(act(cp,Q),cpq)==add(act(cq,P),cqp)
        carry_count+=2; square_count+=1
    fixed=tuple(sum(1 for k in reps if f(k)==k)
                for f in (lambda k:p[k],lambda k:q[k],lambda k:p[q[k]]))
    assert fixed==(16,128,8)
    codefixed=tuple(sum(1 for k in code if f(k)==k) for f in
        (lambda k:sum(((k>>i)&1)<<P[i] for i in range(24)),
         lambda k:sum(((k>>i)&1)<<Q[i] for i in range(24)),
         lambda k:sum(((k>>i)&1)<<P[Q[i]] for i in range(24))))
    assert codefixed==(16,64,4)
    remaining=set(reps); orbits=Counter()
    while remaining:
        k=min(remaining)
        o={k,p[k],p[p[k]],q[k],p[q[k]],p[p[q[k]]]}
        orbits[len(o)]+=1; remaining-=o
    assert orbits=={1:8,2:4,3:40,6:660}
    projection=lambda k:k^p[k]^p[p[k]]
    image=set(map(projection,reps)); ker={k for k in reps if projection(k)==0}
    assert (len(image),len(ker))==(16,256)
    assert sum(q[k]==k for k in image)==8
    assert sum(q[k]==k for k in ker)==16
    # Original individual E8-block tests are not independent four-bit
    # charts: each has image rank five, total rank twelve.
    assert [len({(k>>j)&255 for k in reps}) for j in (0,8,16)]==[32]*3

    samples=list(generator_columns())+[x for i,x in enumerate(reps.values()) if i%257==0]
    mixed=0
    for a in range(4):
        for b in range(1,6):
            n=3**b
            for x in samples:
                y=mod(act(x,P),n)
                z=crt(x,y,a,n)
                assert membership(z) is not None and in_scaled_common(sub(z,x),2**a)
                assert mod(z,n)==y
                for g in (P,Q):
                    w=crt(act(x,g),mod(act(y,g),n),a,n)
                    assert in_scaled_common(sub(w,act(z,g)),2**a*n)
                    mixed+=1
    # All six traversals of dyadic restriction, triadic restriction,
    # and actual lattice action. Compare full quotient, not mod3 only.
    cubes=0
    for a in range(1,4):
        for b in range(2,6):
            for x in samples[:8]:
                for g in (P,Q):
                    start=packet(a,b,x)
                    end=[]
                    for path in permutations(range(3)):
                        t=start
                        for i in path:
                            t=edge(t,i,g)
                        end.append(t)
                    k=2**(a-1)*3**(b-1)
                    assert all(t[:2]==(a-1,b-1) and
                               in_scaled_common(sub(t[2],end[0][2]),k) for t in end)
                    cubes+=1
    return dict(glue_classes=len(reps), glue_fixed=fixed, golay_fixed=codefixed,
                glue_orbits=dict(orbits), carry_checks=carry_count,
                carry_squares=square_count, mixed_action_checks=mixed,
                six_path_cubes=cubes, kernel_checked=False)

if __name__=='__main__':
    print(certify())
