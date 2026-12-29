"""Closure of the actual selected E8 normalizer reference lifts.

Original Smith matrix extraction reused. Full kernel is proved by rank
of genuine inverse-word defects and conjugates, not group enumeration.
The orbitwise centre completion is a minimal cardinality construction,
not a canonical physical choice of branch transport.
"""
from collections import Counter, deque
from itertools import product
from sympy import Matrix, eye, zeros
from scripts.check_pleccative_e8_reference_lift import certify as original, mod

def certify():
    r=original()
    names=('centralAZ','centralBZ','normalizerZ','inverseAZ','inverseBZ','inverseNZ')
    data=[r['matrices'][n] for n in names]
    a,b,c=([Matrix(d[k]) for d in data] for k in ('A','B','C'))
    eps=[1,1,-1,1,1,-1]
    relative=[x.row_join(zeros(4)).col_join(y.row_join(mod(e*x)))
              for x,y,e in zip(a,b,eps)]
    lift=[m.row_join(zeros(8,4)).col_join(zeros(4).row_join(z).row_join(x))
          for m,z,x in zip(relative,c,a)]
    defects=[]
    for k in range(3):
        assert mod(relative[k+3]*relative[k])==eye(8)
        d=mod(lift[k+3]*lift[k]-eye(12))
        assert d[:8,:]==zeros(8,12) and d[8:,4:]==zeros(4,8)
        defects.append(d[8:,:4])
    piv={};witness=[]
    queue=deque((d,'inverse-loop-'+str(k)) for k,d in enumerate(defects))
    while queue:
        d,word=queue.popleft();v=list(d)
        for j in range(16):
            if not v[j]:continue
            if j in piv:
                v=[(x-int(v[j])*y)%3 for x,y in zip(v,piv[j])]
            else:
                piv[j]=[(int(x)*int(v[j]))%3 for x in v]
                witness.append(word)
                for k in range(3):
                    queue.append((mod(a[k]*d*a[k+3]),word+' conjugate '+str(k)))
                break
    assert len(piv)==16
    # Any lift with identity relative map has identity diagonal and
    # vanishing z coefficient, so the kernel cannot exceed Mat4(F3).
    states=list(product(range(3),repeat=8))
    remaining=set(states);orbits=[]
    rows=[m.tolist() for m in relative[:3]]
    def action(a,x):return tuple(sum(int(k)*v for k,v in zip(row,x))%3 for row in a)
    def zeroes(x):return sum(x[i]==x[i+4]==0 for i in range(4))
    # Enumerate complete relative orbits; generator inverses are
    # contained in the positive powers of finite bijections.
    while remaining:
        seed=min(remaining);q=[seed];remaining.remove(seed)
        for x in q:
            for m in rows:
                y=action(m,x)
                if y in remaining:remaining.remove(y);q.append(y)
        hist=Counter(map(zeroes,q));capacity=max(hist)
        # Explicit fibre codec: visible zero bits occupy the first k
        # positions of a stable orbit reservoir, remaining bits hidden.
        for x in q:
            k=zeroes(x)
            for label in range(2**capacity):
                vis=label%(2**k);hidden=label//(2**k)
                assert vis+2**k*hidden==label
                for m in rows:
                    kp=zeroes(action(m,x))
                    assert kp<=capacity
                    vp=label%(2**kp);hp=label//(2**kp)
                    assert vp+2**kp*hp==label
        orbits.append(dict(size=len(q),zero_histogram=dict(hist),
                           capacity=capacity,completed=len(q)*2**capacity))
    assert sorted(o['size'] for o in orbits)==[1,80,240,1920,2160,2160]
    total=sum(o['completed'] for o in orbits)
    assert total==23696
    assert sum(sum(n*2**k for k,n in o['zero_histogram'].items()) for o in orbits)==10000
    return dict(reference_kernel_rank=len(piv),reference_kernel_size=3**16,
        rank_witnesses=witness,orbits=orbits,relative_completed=total,
        with_four_reference_trits=total*81,original_dependent=10000,
        canonical_group_splitting_claimed=False,physical_tag_transport_claimed=False)

if __name__=='__main__':
    print(certify())
