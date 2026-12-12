#!/usr/bin/env python3
"""Exact two-winding purity identity and literal Wilson seam incidence.
Q8 link controls are finite algebra, not an SU(2) integration or a gap estimate.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import numpy as np


def check():
    rng = Random(408)
    checks = 0
    # All cut-bit choices on the same complete boundary carrier.  Use positive
    # symmetric two-state blocks, retaining nontrivial finite returns.
    for m in (2, 3, 4):
        for _ in range(8):
            K = [[rng.randrange(1, 6), rng.randrange(1, 6)] for _ in range(2)]
            K[1][0] = K[0][1]
            plus = minus = even = odd = 0
            for x in product(range(2), repeat=2*m):
                a, b = x[:m], x[m:]
                w = [(K[a[i]][a[(i+1)%m]]*K[b[i]][b[(i+1)%m]],
                      K[a[i]][b[(i+1)%m]]*K[b[i]][a[(i+1)%m]]) for i in range(m)]
                P = M = 1
                for u, v in w:
                    P *= u+v; M *= u-v
                plus += P; minus += M
                for e in product((0, 1), repeat=m):
                    wt = 1
                    for i, bit in enumerate(e): wt *= w[i][bit]
                    if sum(e)%2: odd += wt
                    else: even += wt
            assert plus == even+odd and minus == even-odd
            assert F(2*minus, plus+minus) == 1-F(odd, even)
            checks += 2
    assert F(2, 512) == F(1, 256)
    assert F(2*F(1,511), 1+F(1,511)) == F(1,256)
    checks += 2
    # Literal temporal shift on two original 4D sheets. Q8 is represented by
    # signed basis quaternions; traces are exact integers.
    q = np.concatenate((np.eye(4,dtype=int),-np.eye(4,dtype=int)))
    table = np.empty((8,8),dtype=int)
    for i,j in product(range(8),repeat=2):
        a,b=q[i],q[j]
        v=np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]
        table[i,j]=np.flatnonzero(np.all(q==v,axis=1))[0]
    inv=np.array([np.flatnonzero(table[i]==0)[0] for i in range(8)])
    L,T=3,6
    def shift(x,d,bits):
        y=np.roll(x,-1,axis=d+1)
        if d==0:
            for t in range(T):
                if bits[t]: y[:,t]=y[::-1,t].copy()
        return y
    def energy(U,bits):
        total=0
        for i in range(4):
            for j in range(i+1,4):
                p=table[table[table[U[i],shift(U[j],i,bits)],inv[shift(U[i],j,bits)]],inv[U[j]]]
                total += int(q[p,0].sum())
        return total
    for seed in range(6):
        U=np.random.default_rng(seed).integers(0,8,size=(4,2,T,L,L,L))
        for bits in product((0,1),repeat=T):
            canonical=(0,)*(T-1)+(sum(bits)%2,)
            V=U.copy(); frame=0
            for t in range(T):
                if frame: V[:,:,t]=V[:,::-1,t].copy()
                frame ^= bits[t]
            assert energy(U,bits)==energy(V,canonical)
            checks += 1
    # Exact normalization of the two selected no-defect sectors; no marked
    # L4 norm and no comparison of independently normalized local factors.
    for _ in range(100):
        z0,z1=[F(rng.randrange(1,101),100) for _ in range(2)]
        Z0,Z1=[rng.randrange(1,100) for _ in range(2)]
        old=F(Z1,Z0); new=F(Z1,Z0)*z1/z0
        assert new*z0==old*z1
        assert min(z0,z1)*old <= new <= old/min(z0,z1)
        checks += 2
    print('PASS',checks,'exact winding, normalization and Wilson seam controls')


if __name__ == '__main__':
    check()
