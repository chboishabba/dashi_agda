"""Exact ternary marginal reopening and spectral residual checks (DASHI)."""
from itertools import product, combinations
from collections import Counter
from random import Random
from fractions import Fraction
from math import comb

P = ((1, 0), (0, 1), (-1, -1))

def pts(d):
    return tuple(product(range(3), repeat=d))

def add(a, b):
    return a[0]+b[0], a[1]+b[1]

def scale(n, a):
    return n*a[0], n*a[1]

def spectrum(f, d):
    X = pts(d)
    return {k: sum_pair(scale(f[x], P[sum(a*b for a,b in zip(k,x))%3]) for x in X) for k in X}

def sum_pair(xs):
    a=b=0
    for u,v in xs:
        a+=u; b+=v
    return a,b

def marginal(f, d, J):
    out = Counter()
    for x in pts(d):
        out[tuple(x[j] for j in J)] += f[x]
    return {x:out[x] for x in pts(len(J))}

def marginals(f,d):
    return {j:marginal(f,d,tuple(i for i in range(d) if i!=j)) for j in range(d)}

def reopen(d, m, interior):
    # Start with all non-anchor coordinates; progressively solve each
    # missing entry by its one-axis line sum. Fixed least anchor axis.
    f=dict(interior)
    for k in range(1,d+1):
        for x in pts(d):
            if x.count(2)!=k: continue
            j=x.index(2)
            line=x[:j]+x[j+1:]
            f[x]=m[j][line]-sum(f[x[:j]+(a,)+x[j+1:]] for a in (0,1))
    return f

def compatible(m,d):
    # All overlaps of the codimension-one marginal tables.
    for i,j in combinations(range(d),2):
        ki=j-(j>i); kj=i-(i>j)
        for y in pts(d-2):
            a=sum(m[i][y[:ki]+(t,)+y[ki:]] for t in range(3))
            b=sum(m[j][y[:kj]+(t,)+y[kj:]] for t in range(3))
            if a!=b: return False
    return True

def zero_line_basis(d,u):
    return {x:prod_sign(x,u) for x in pts(d)}

def prod_sign(x,u):
    r=1
    for a,b in zip(x,u):
        r*=int(a==b)-int(a==2)
    return r

def run():
    rng=Random(3691597); checks=0
    for d in range(1,5):
        X=pts(d); I=tuple(product((0,1),repeat=d))
        assert Counter(sum(a!=0 for a in k) for k in X)=={k:comb(d,k)*2**k for k in range(d+1)};checks+=1
        for u in I:
            b=zero_line_basis(d,u)
            assert all(v==0 for m in marginals(b,d).values() for v in m.values());checks+=1
            assert all(b[v]==int(u==v) for v in I);checks+=1
            B=spectrum(b,d)
            assert all(v==(0,0) for k,v in B.items() if 0 in k);checks+=1
        for _ in range(25):
            f={x:rng.randint(-5,5) for x in X}
            m=marginals(f,d)
            assert compatible(m,d);checks+=1
            g=reopen(d,m,{x:f[x] for x in I})
            assert g==f;checks+=1
            h=reopen(d,m,{x:rng.randint(-5,5) for x in I})
            assert marginals(h,d)==m;checks+=1
            F=spectrum(f,d); H=spectrum(h,d)
            for k in X:
                if 0 in k:
                    j=k.index(0); J=tuple(i for i in range(d) if i!=j)
                    v=sum_pair(scale(w,P[sum(a*b for a,b in zip(k[:j]+k[j+1:],y))%3]) for y,w in m[j].items())
                    assert F[k]==H[k]==v;checks+=1
                assert F[tuple(-a%3 for a in k)]==(F[k][0]-F[k][1],-F[k][1]);checks+=1
            # Parseval in integer-pair norm (unscaled transform).
            assert sum(a*a-a*b+b*b for a,b in F.values())==3**d*sum(v*v for v in f.values());checks+=1
            # Conditional mean completion by inclusion-exclusion of margins.
            # It is the orthogonal projection onto modes with a zero coordinate.
            q={x:Fraction(0) for x in X}
            for s in range(d):
                for J in combinations(range(d),s):
                    M=marginal(f,d,J)
                    for x in X:q[x]+=(-1)**(d-s+1)*Fraction(M[tuple(x[j] for j in J)],3**(d-s))
            D={x:f[x]-q[x] for x in X}
            assert all(v==0 for M in marginals(D,d).values() for v in M.values());checks+=1
            assert sum(q[x]*D[x] for x in X)==0;checks+=1
    print('PASS exact basis, reopening, marginal Fourier and Parseval:',checks,'assertions')
    X=pts(3); I=tuple(product((0,1),repeat=3))
    # All pair counts one: Latin-square packets. Enumerate only 8 anchors.
    m={j:{y:1 for y in pts(2)} for j in range(3)}
    sols=[]
    for bits in product((0,1),repeat=8):
        f=reopen(3,m,dict(zip(I,bits)))
        assert marginals(f,3)==m
        if set(f.values())<={0,1}:sols.append(tuple(x for x in X if f[x]))
    expected={tuple(x for x in X if x[2]==(a*x[0]+b*x[1]+c)%3) for a,b,c in product((1,2),(1,2),range(3))}
    assert set(sols)==expected and len(sols)==12
    # Character support has DC plus the two conjugate face modes.
    for a,b,c in product((1,2),(1,2),range(3)):
        f={x:int(x[2]==(a*x[0]+b*x[1]+c)%3) for x in X}
        F=spectrum(f,3)
        assert F[(0,0,0)]==(9,0)
        k=(-a%3,-b%3,1)
        assert F[k]==scale(9,P[c])
        assert {k for k,v in F.items() if v!=(0,0)}=={(0,0,0),k,tuple(-t%3 for t in k)}
    # A closed seam obstruction: identical unary marginals, incompatible pair support.
    m={0:{(y,z):int(y==z) for y,z in pts(2)},1:{(x,z):int(z==(x+1)%3) for x,z in pts(2)},2:{(x,y):int(x==y) for x,y in pts(2)}}
    assert compatible(m,3)
    assert not any(set(reopen(3,m,dict(zip(I,b))).values())<={0,1} for b in product((0,1),repeat=8))
    # Every compatible signed lift still satisfies all input marginals.
    g=reopen(3,m,{x:0 for x in I})
    assert marginals(g,3)==m and min(g.values())<0
    print('PASS 256 anchor candidates -> 12 Latin packets; 12 mixed-mode signatures; 256 impossible seam candidates')
    # Full binary test for d=2: every lower-order ambiguity is resolved by anchors.
    for bits in product((0,1),repeat=9):
        f=dict(zip(pts(2),bits))
        assert reopen(2,marginals(f,2),{x:f[x] for x in product((0,1),repeat=2)})==f
    print('PASS all 512 binary two-coordinate packets')

if __name__=='__main__':
    run()
