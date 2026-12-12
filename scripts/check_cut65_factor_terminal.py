#!/usr/bin/env python3
"""Public path-product marginal from supplied sums of product factors.
No dense acquisition in compact evaluator; exact integers, both channels.
"""
from itertools import product
from time import perf_counter
import numpy as np
import check_cut64_terminal_path as T
import check_cut63_shell_gram as S

# Input per real channel: [(base_vector, list of three-entry tail factors), ...].
# Signed cross terms are necessary; no orthogonality assumption on factors.
class Meter:
    def __init__(self):
        self.mul = 0
        self.add = 0

    def times(self, a, b):
        self.mul += 1
        return a*b

    def plus(self, a, b):
        self.add += 1
        return a+b


def transform3(v, m):
    a,b,c = v
    q = m.plus(a,c)
    return (m.plus(q,b),m.plus(a,-c),m.plus(q,-m.times(2,b)))


def shell_pairs(u,v,m):
    # Coefficients of product_j (2*u0*v0 + 3*u1*v1*z + u2*v2*z^3).
    h = [1]
    for a,b in zip(u,v):
        w = [m.times(2,m.times(a[0],b[0])),m.times(3,m.times(a[1],b[1])),m.times(a[2],b[2])]
        out = [0]*(len(h)+3)
        for i,x in enumerate(h):
            if x:
                for s,y in zip((0,1,3),w):
                    if y:
                        out[i+s] = m.plus(out[i+s],m.times(x,y))
        h = out
    return h


def compact(channels,k,r,t):
    b=3**k; m=Meter(); out=[0]*b
    eig=T.eig_table(k)
    # Shared powers, at most 3(k+r)+1; include construction cost.
    powers={}
    for s in range(3*(k+r)+1):
        powers[s],count=T.power(3-s,t); m.mul+=count
    peak_bits=0
    for terms in channels:
        R=len(terms)
        if not R:
            continue
        ts=[[transform3(v,m) for v in tail] for _,tail in terms]
        bs=[]
        for base,_ in terms:
            a=np.array(base,dtype=object).reshape((3,)*k)
            for axis in range(k):
                a=T.transform(a,axis); m.mul+=b//3; m.add+=4*b//3
            bs.append(a.reshape(-1))
        # Pair polynomials are built once; symmetry halves pair work.
        pairs=[(i,j,shell_pairs(ts[i],ts[j],m)) for i in range(R) for j in range(i,R)]
        for s in range(3*r+1):
            active=[(i,j,h[s]) for i,j,h in pairs if h[s]]
            if not active:
                continue
            vs=[]
            for a in bs:
                y=np.array([m.times(x,powers[int(e)+s]) for x,e in zip(a,eig)],dtype=object).reshape((3,)*k)
                for axis in range(k):
                    y=T.transform(y,axis,True); m.mul+=b; m.add+=4*b//3
                vs.append(y.reshape(-1))
            for i,j,w in active:
                if i!=j:
                    w=m.times(2,w)
                for p in range(b):
                    out[p]=m.plus(out[p],m.times(w,m.times(vs[i][p],vs[j][p])))
            peak_bits=max(peak_bits,max(abs(int(x)).bit_length() for x in out))
    return out,6**(2*k+r),m,peak_bits


def dense(terms,k,r):
    out=np.zeros((3,)*(k+r),dtype=object)
    for base,tail in terms:
        a=np.array(base,dtype=object).reshape((3,)*k)
        for v in tail:
            a=np.multiply.outer(a,np.array(v,dtype=object))
        out+=a
    return out


def fixture(k,r,R,seed):
    rng=np.random.default_rng(seed)
    return [[(rng.integers(-3,4,size=3**k).tolist(),rng.integers(-2,3,size=(r,3)).tolist()) for _ in range(R)] for _ in range(2)]


def main():
    checks=0
    for k,r,R in ((3,3,2),(3,6,3),(6,3,2)):
        channels=fixture(k,r,R,650+k+r+R)
        a,b=(dense(c,k,r) for c in channels)
        for t in (0,1,3,8,32):
            start=perf_counter(); got,D,m,bits=compact(channels,k,r,t); ct=perf_counter()-start
            start=perf_counter(); want,ds,dm,da,db=T.terminal(a,b,k,t); dt=perf_counter()-start
            assert D==ds and list(want)==got
            fine,df=T.direct(a,b,k,t)
            assert all(x==D*y for x,y in zip(got,fine))
            checks+=len(got)*2
            print(f'{3**(k+r)}->{3**k} rank={R}/channel t={t}: PASS; compact mul/add={m.mul}/{m.add}; dense spectral mul={dm}; direct mul={df}; compact/dense spectral s={ct:.5f}/{dt:.5f}; output bits={bits}')
    # Interference/cancellation: same supplied factors with opposite signs.
    base=[1]*27; tail=[[1,1,1]]*6
    terms=[(base,tail),([-x for x in base],tail)]
    got,D,_,_=compact([terms,[]],3,6,8)
    assert all(x==0 for x in got)
    # A constant product is an exact all-depth control, no dense field allocated.
    for r in (12,30,60):
        t=32; start=perf_counter()
        got,D,m,bits=compact([[(base,[[1,1,1]]*r)],[]],3,r,t)
        assert all(x==D*3**r*3**(2*t) for x in got)
        print(f'compact-only r={r}: fine sites={3**(3+r)} (not allocated); input scalars={27+3*r}; mul/add={m.mul}/{m.add}; seconds={perf_counter()-start:.5f}')
    # Verify polynomial coefficient grouping independently by exhaustive modes.
    rng=np.random.default_rng(650)
    for r in range(1,7):
        u=rng.integers(-4,5,size=(r,3)).tolist(); v=rng.integers(-4,5,size=(r,3)).tolist()
        got=shell_pairs(u,v,Meter()); want=[0]*(3*r+1)
        for idx in product(range(3),repeat=r):
            q=1
            for j,i in enumerate(idx): q*= (2,3,1)[i]*u[j][i]*v[j][i]
            want[sum(S.lam[i] for i in idx)]+=q
        assert got==want
        checks+=len(got)
    print(f'PASS {checks} exact comparisons; cancellation and three compact-only all-depth controls')
    print('BOUNDARY: supplied factor representation, real linear path dynamics, base marginal only. No dense-to-factor inference or full bit/peak memory claim.')


if __name__=='__main__':
    main()
