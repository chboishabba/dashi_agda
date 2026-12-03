#!/usr/bin/env python3
"""Public linear path-product model: exact marginal squared masses, not full joint law.
All arithmetic uses Python integers in NumPy object arrays. No floating approximation.
"""
from itertools import product
from collections import Counter
import numpy as np
import check_hyperfabric_27_729_19683_refinement as G

V = np.array([[1,1,1],[1,0,-1],[1,-2,1]], dtype=object)
L = np.array([[1,-1,0],[-1,2,-1],[0,-1,1]], dtype=object)
lam = (0,1,3)
norm = (3,2,6)


def lap(a):
    out = np.zeros_like(a)
    for i in range(a.ndim):
        x = np.moveaxis(a,i,0)
        y = np.moveaxis(out,i,0)
        y[0] += x[0]-x[1]
        y[1] += 2*x[1]-x[0]-x[2]
        y[2] += x[2]-x[1]
    return out


def step(a):
    return 3*a-lap(a)


def tail_transform(a, keep):
    for axis in range(keep,a.ndim):
        x = np.moveaxis(a,axis,0)
        y = V @ x.reshape(3,-1)
        a = np.moveaxis(y.reshape(x.shape),0,axis)
    return a.reshape(3**keep,-1)


def base_matrix(keep):
    points = tuple(G.sites(keep))
    n = len(points)
    A = np.zeros((n,n),dtype=object)
    for j,p in enumerate(points):
        for i,q in enumerate(points):
            A[i,j] = 3*int(p==q)-G.laplace(lambda x: int(x==p),q)
    return A


def acquire(real, imag, keep):
    r = real.ndim-keep
    D = 6**r
    x,y = tail_transform(real,keep),tail_transform(imag,keep)
    b = x.shape[0]
    shells = {}
    for j,idx in enumerate(product(range(3),repeat=r)):
        s = sum(lam[i] for i in idx)
        n = 1
        for i in idx:
            n *= norm[i]
        assert D%n==0
        w = D//n
        if s not in shells:
            shells[s] = np.zeros((b,b),dtype=object)
        shells[s] += w*(np.outer(x[:,j],x[:,j])+np.outer(y[:,j],y[:,j]))
    return shells,D


def mass(shells):
    return sum((np.diag(g) for g in shells.values()))


def sparse_left(A,g):
    out = np.zeros_like(g)
    count = 0
    for i,row in enumerate(A):
        for j,v in enumerate(row):
            if v:
                out[i] += v*g[j]
                count += g.shape[1]
    return out,count


def evolve(shells,A):
    out = {}; count = 0
    for s,g in shells.items():
        B = A-s*np.eye(len(A),dtype=object)
        t,n = sparse_left(B,g)
        v,m = sparse_left(B,t.T)
        out[s] = v.T
        count += n+m
    return out,count


def acquire_hybrid(real,imag,keep):
    r = real.ndim-keep
    x,y = tail_transform(real,keep),tail_transform(imag,keep)
    D,b = 6**r,x.shape[0]
    groups = {}
    for j,idx in enumerate(product(range(3),repeat=r)):
        s = sum(lam[i] for i in idx)
        n = 1
        for i in idx:
            n *= norm[i]
        groups.setdefault(s,[]).append((j,D//n))
    result = {}
    for s,items in groups.items():
        ids = [j for j,w in items]
        w = np.array([w for j,w in items]*2,dtype=object)
        X = np.concatenate((x[:,ids],y[:,ids]),axis=1)
        if X.size > b*b:
            result[s] = (None,(X*w)@X.T)
        else:
            result[s] = (w,X)
    return result,D


def hybrid_mass(h):
    return sum(np.diag(X) if w is None else ((X*X)*w).sum(axis=1)
               for w,X in h.values())


def hybrid_step(h,A):
    result = {}; count = 0
    for s,(w,X) in h.items():
        B = A-s*np.eye(len(A),dtype=object)
        Y,n = sparse_left(B,X); count += n
        if w is None:
            Y,n = sparse_left(B,Y.T); count += n
            Y = Y.T
        result[s] = (w,Y)
    return result,count


def replay(keep,depth):
    shape = (3,)*depth
    real = np.array([G.field(p) for p in G.sites(depth)],dtype=object).reshape(shape)
    rng = np.random.default_rng(63+depth)
    imag = rng.integers(-2,3,size=shape).astype(object)
    A = base_matrix(keep)
    # Check the actual donor graph stencil, not just another copy of it.
    original = dict(zip(G.sites(depth),real.flat))
    assert all(a==3*original[p]-G.laplace(original.__getitem__,p)
               for p,a in zip(G.sites(depth),step(real).flat))
    shells,D = acquire(real,imag,keep)
    hybrid,Dh = acquire_hybrid(real,imag,keep)
    assert Dh==D
    slots=sum(X.size for w,X in hybrid.values())
    weights=sum(w.size for w,X in hybrid.values() if w is not None)
    hybrid_mults=0
    b = 3**keep; m = 3**(depth-keep)
    check = 0; mults = 0
    for t in range(4):
        direct = (real.reshape(b,m)**2+imag.reshape(b,m)**2).sum(axis=1)
        assert np.array_equal(mass(shells),D*direct)
        assert np.array_equal(hybrid_mass(hybrid),D*direct)
        assert all(np.array_equal(g,g.T) for g in shells.values())
        check += 2*b
        if t != 3:
            real,imag = step(real),step(imag)
            shells,n = evolve(shells,A); mults += n
            hybrid,n = hybrid_step(hybrid,A); hybrid_mults += n
    packed=len(shells)*b*(b+1)//2
    print(f'PASS {3**depth}->{b}: {check} marginal-mass equalities; {len(shells)} shells; '
          f'{packed} symmetric slots (actual dense {len(shells)*b*b}); '
          f'{2*b*m} explicit real amplitude slots; {mults} sparse-congruence scalar multiplies / 3 stages')
    print(f'HYBRID: {slots} dense scalar slots + {weights} fixed weights; {hybrid_mults} update scalar multiplies / 3 stages')
    # Derived scalar multiplication occurrences for these literal arithmetic schedules.
    # No claim about elapsed time, optimality, or +/-1 compiler simplification.
    transform_mults = 6*(depth-keep)*3**depth
    gram_mults = (b*b+b)*(2*m-weights)
    fine_mults = 6*3**depth*(1+depth//3)  # these depths divisible by 3
    print(f'LEDGER: derived transform {transform_mults}, Gram acquisition {gram_mults}, '
          f'fine stencil {fine_mults} scalar multiplies / 3 stages; '
          'excludes metadata, base construction, reads, additions, bit costs, output')
    return check


def main():
    assert np.array_equal(V@V.T,np.diag(norm))
    assert np.array_equal(V@L,np.diag(lam)@V)
    checks=replay(3,6)+replay(3,9)
    # Equal initial total Gram, different shell => different next mass.
    # Equal norm using two real channels in the constant shell versus one in eigenvalue 3.
    a=np.array([1,1,1],dtype=object); z=np.array([1,-2,1],dtype=object)
    assert sum(a*a+a*a)==sum(z*z)==6
    assert sum((3*a-L@a)**2)*2==54 and sum((3*z-L@z)**2)==0
    # Same diagonal but different base coherence under a real mixing operator.
    p=np.array([1,1],dtype=object); q=np.array([1,-1],dtype=object)
    B=np.array([[1,1],[1,-1]],dtype=object)
    assert np.array_equal(p*p,q*q) and not np.array_equal((B@p)**2,(B@q)**2)
    # Dimension check: a dense shell Gram is not always a compression.
    for k,r in ((3,3),(3,6),(6,3)):
        counts=Counter(sum(lam[i] for i in idx) for idx in product(range(3),repeat=r))
        b=3**k; m=3**r
        print(f'CAPACITY k={k},r={r}: {len(counts)} shells, packed {len(counts)*b*(b+1)//2}, '
              f'complex fine {2*b*m} real slots, shell multiplicities {dict(sorted(counts.items()))}')
    print(f'PASS {checks} exact marginal masses; shell and coherence collision controls')


if __name__=='__main__':
    main()
