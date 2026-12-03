#!/usr/bin/env python3
"""Public path-product terminal quadratic marginal; exact integer arithmetic.
Compare original stencil, shell hybrid, and tensor spectral terminal evaluation.
Not an arbitrary circuit or cryptographic algorithm.
"""
from itertools import product
from time import perf_counter
import numpy as np
import check_cut63_shell_gram as S
import check_hyperfabric_27_729_19683_refinement as G


def transform(a, axis, inverse=False):
    x = np.moveaxis(a,axis,0)
    u,v,w = x
    if inverse:
        # 6 V^-1 = V^T diag(2,3,1). Shared scalar products.
        u2,v3,w2 = 2*u,3*v,2*w
        q = u2+w
        y = np.stack((q+v3,u2-w2,q-v3))
    else:
        q = u+w
        y = np.stack((q+v,u-w,q-2*v))
    return np.moveaxis(y,0,axis)


def eig_table(d):
    return np.array([sum(S.lam[j] for j in p) for p in product(range(3),repeat=d)],dtype=object)


def power(x,n):
    result, count = 1,0
    while n:
        if n&1:
            result *= x
            count += 1
        n >>= 1
        if n:
            x *= x
            count += 1
    return result,count


def weights(r):
    # integer-scaled Parseval weights 6^r / product(norm)
    w = np.array([1],dtype=object)
    for _ in range(r):
        w = np.multiply.outer(w,np.array([2,3,1],dtype=object)).reshape(-1)
    return w


def terminal(real,imag,keep,t):
    d = real.ndim; n=real.size; r=d-keep
    b,m=3**keep,3**r
    mults=adds=0
    # Pay construction of common spectral powers once per distinct eigenvalue.
    es=eig_table(d)
    powers={}
    for e in set(es):
        powers[e],count=power(3-e,t)
        mults += count
    p=np.array([powers[e] for e in es],dtype=object).reshape(real.shape)
    out=np.zeros(b,dtype=object)
    w=weights(r)
    mults += sum(3**j for j in range(1,r+1))
    peak=0
    for a in (real,imag):
        for axis in range(d):
            a=transform(a,axis)
            mults += n//3; adds += 4*n//3
        a=a*p; mults+=n
        for axis in range(keep):
            a=transform(a,axis,True)
            mults+=n; adds+=4*n//3
        peak=max(peak,max(abs(int(v)).bit_length() for v in a.flat))
        v=a.reshape(b,m)
        out += ((v*v)*w).sum(axis=1)
        mults+=2*n; adds+=n
    return out,6**(2*keep+r),mults,adds,peak


def direct(real,imag,keep,t):
    d=real.ndim; n=real.size; b=3**keep
    for _ in range(t):
        real,imag=S.step(real),S.step(imag)
    # Literal stencil: 3*x and one 2*x midpoint per fibre per axis.
    mults=2*t*(n+d*n//3)+2*n
    return (real.reshape(b,-1)**2+imag.reshape(b,-1)**2).sum(axis=1),mults


def run(d,keep):
    n=3**d; shape=(3,)*d
    real=np.array([G.field(p) for p in G.sites(d)],dtype=object).reshape(shape)
    imag=np.random.default_rng(64+d).integers(-2,3,size=shape).astype(object)
    # Verify optimized forward/inverse axis kernels exactly.
    for axis in range(d):
        assert np.array_equal(transform(real,axis),np.moveaxis((S.V @ np.moveaxis(real,axis,0).reshape(3,-1)).reshape(np.moveaxis(real,axis,0).shape),0,axis))
        assert np.array_equal(transform(transform(real,axis),axis,True),6*real)
    # Explicit dense input; no product-state assumption.
    for t in (0,1,3,8,32,64):
        start=perf_counter(); got,D,mc,ac,bits=terminal(real,imag,keep,t); spec_time=perf_counter()-start
        start=perf_counter(); expected,dc=direct(real,imag,keep,t); direct_time=perf_counter()-start
        assert np.array_equal(got,D*expected)
        assert (sum(got)==0)==(sum(expected)==0)
        if sum(expected):
            assert all(x*sum(expected)==y*sum(got) for x,y in zip(got,expected))
        print(f'{n}->{3**keep} t={t}: PASS {3**keep} masses; spectral mults={mc}, adds={ac}, direct mults={dc}, spectral final max bits={bits}; seconds {spec_time:.4f}/{direct_time:.4f}')
    return 6*3**keep


def main():
    assert np.array_equal(S.V@S.L,np.diag(S.lam)@S.V)
    assert np.array_equal(S.V@S.V.T,np.diag(S.norm))
    checks=run(6,3)+run(9,3)+run(9,6)
    # Full Gram is not required for a terminal row; phase still matters.
    a=np.array([1,1,0],dtype=object); b=np.array([1,-1,0],dtype=object)
    assert np.array_equal(a*a,b*b) and not np.array_equal(S.step(a)**2,S.step(b)**2)
    print(f'PASS {checks} exact terminal marginal masses; normalized law and phase controls')
    print('BOUNDARY: public real path dynamics, dense input, terminal-only consumer; no full joint law or arbitrary unitary claim. Counts are literal scalar occurrences, not bit-cost or optimality.')


if __name__=='__main__':
    main()
