"""Finite exact controls for affine parity separators; not Wilson integration."""
from fractions import Fraction as F
from itertools import product
from random import Random
import json


def rank(rows):
    basis = {}
    for t in rows:
        while t:
            p = t.bit_length()-1
            if p in basis:
                t ^= basis[p]
            else:
                basis[p] = t
                break
    return len(basis)


def dot(a,b):
    return (a & b).bit_count()%2


def mass(n, rows, bits):
    # Count the literal affine lifts, including frustration.
    w = F(1)
    active = []
    for (t,b,a), z in zip(rows,bits):
        if z:
            w *= a
            active.append((t,b))
    return w*sum(all(dot(t,x)==b for t,b in active) for x in range(1<<n))


def run():
    rng=Random(20261206)
    checks=0
    for n in range(3,7):
        for _ in range(36):
            ts=[t for t in range(1,1<<n) if t.bit_count()%2==0]
            rows=[(rng.choice(ts),rng.randrange(2),F(rng.randrange(1,8),rng.randrange(1,5))) for _ in range(7)]
            y=rng.randrange(1,1<<n)
            cut=[i for i,(t,b,w) in enumerate(rows) if dot(t,y)]
            rest=[i for i in range(len(rows)) if i not in cut]
            for ext in product((0,1),repeat=len(rest)):
                a=[0]*len(rows)
                for i,z in zip(rest,ext): a[i]=z
                m0=mass(n,rows,a)
                if not m0:continue
                total=F(0)
                for inner in product((0,1),repeat=len(cut)):
                    for i,z in zip(cut,inner):a[i]=z
                    total+=mass(n,rows,a)
                p=m0/total
                q=F(1)
                for i in cut:q*=1+rows[i][2]
                assert p>=2/(1+q);checks+=1
                # At a blank separator every odd crossing character cancels.
                for u in ts:
                    if dot(u,y):
                        vals=[(-1)**dot(u,x) for x in range(1<<n) if all(not z or dot(rows[i][0],x)==rows[i][1] for i,z in zip(rest,ext))]
                        # rest uses actual rest indices; no use of the filled cut.
                        assert sum(vals)==0;checks+=1
            # Multi-witness projected rank bound, all other rows inactive.
            ys=[y,rng.randrange(1,1<<n)]
            proj=[sum(dot(t,z)<<k for k,z in enumerate(ys)) for t,b,w in rows]
            cut=[i for i,z in enumerate(proj) if z]
            den=F(0); reduced=F(0)
            for bits in product((0,1),repeat=len(cut)):
                a=[0]*len(rows);w=F(1);rr=[]
                for i,z in zip(cut,bits):
                    a[i]=z
                    if z:w*=rows[i][2];rr.append(proj[i])
                den+=mass(n,rows,a)/2**n
                reduced+=w/F(2**rank(rr))
            assert den<=reduced;checks+=1
            # Independent computation of the projected partition.
            exp=F(0)
            for z in range(4):
                w=F(1)
                for i in cut:
                    if dot(proj[i],z)==0:w*=1+rows[i][2]
                exp+=w/4
            assert reduced==exp;checks+=1
    # Disjoint temporal cuts on a chain, with duplicate frustrated rows.
    for n in range(3,7):
        rows=[((1<<i)|(1<<(i+1)),b,F(i+b+1,2)) for i in range(n-1) for b in (0,1)]
        total=F(0);survive=F(0)
        for bits in product((0,1),repeat=len(rows)):
            z=mass(n,rows,bits);total+=z
            if all(bits[2*i] or bits[2*i+1] for i in range(n-1)):survive+=z
        upper=F(1)
        for i in range(n-1):
            a,b=rows[2*i][2],rows[2*i+1][2]
            upper*=1-2/(1+(1+a)*(1+b))
        assert survive/total<=upper;checks+=1
    return {'checks':checks,'status':'PASS','scope':'exact affine parity separator, multi-witness projected rank partition, frustrated disjoint cuts'}


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
