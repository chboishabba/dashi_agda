#!/usr/bin/env python3
"""Exact public rational path model; one bounded root ticket, no child RNG."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import defaultdict, Counter
from random import Random

V=((1,1,1),(1,0,-1),(1,-2,1)); W=(2,3,1); E=(0,1,3)

def hat(u):
    return [sum(a*b for a,b in zip(row,u)) for row in V]

def mass(fs,p,t):
    total=0
    for a,f in enumerate(fs):
        for b in range(a,len(fs)):
            tab={(0,0):1}
            for i,(u,v) in enumerate(zip(f,fs[b])):
                u,v=hat(u),hat(v)
                if i<len(p):
                    x=p[i]
                    K=[(E[j],E[k],W[j]*V[j][x]*u[j]*W[k]*V[k][x]*v[k]) for j,k in product(range(3),repeat=2)]
                else:
                    K=[(E[j],E[j],6*W[j]*u[j]*v[j]) for j in range(3)]
                nxt=defaultdict(int)
                for (s,q),z in tab.items():
                    for j,k,w in K:
                        if w: nxt[s+j,q+k]+=z*w
                tab={k:z for k,z in nxt.items() if z}
            total+=(1 if a==b else 2)*sum(z*(3-s)**t*(3-q)**t for (s,q),z in tab.items())
    return total

def common_scale(fs):
    return prod(Q(x).denominator for f in fs for u in f for x in u)

def count(fs,p,t,D):
    z=Q(mass(fs,p,t))*D*D
    assert z.denominator==1 and z>=0
    return z.numerator

def walk(n,N,u,read):
    if not 0<=u<N: return None
    p=(); reads=0; lo=0; m=N
    for _ in range(n):
        a,b=(read(p+(j,)) for j in (0,1)); reads+=2
        assert 0<=a and 0<=b and a+b<=m
        if u<a: j=0; m=a
        elif u<a+b: j=1; u-=a; lo+=a; m=b
        else: j=2; u-=a+b; lo+=a+b; m-=a+b
        p+=(j,)
        assert 0<=u<m
    return p,lo,m,reads

def draw(N,tape,k):
    if N<=0: return None,0
    b=(N-1).bit_length()
    if b==0: return 0,0
    for i,u in enumerate(tape[:k]):
        assert 0<=u<1<<b
        if u<N: return u,(i+1)*b
    return None,min(k,len(tape))*b

def step(a):
    return {p:3*x-sum(x-a[p[:i]+(j,)+p[i+1:]] for i,v in enumerate(p) for j in (v-1,v+1) if 0<=j<3) for p,x in a.items()}

def main():
    rng=Random(73); counts=routes=refusals=tapes=0
    for d in range(4):
        for trial in range(4):
            fs=[tuple(tuple(Q(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(3)) for _ in range(d)) for _ in range(2)]
            D=common_scale(fs)
            dense={p:sum(prod(f[i][x] for i,x in enumerate(p)) for f in fs) for p in product(range(3),repeat=d)}
            for t in range(3):
                widths={p:int((D*6**d*x)**2) for p,x in dense.items()}
                assert all(Q(D*x).denominator==1 for x in dense.values())
                pref=defaultdict(int)
                for p,w in widths.items():
                    for k in range(d+1): pref[p[:k]]+=w
                def read(p): return count(fs,p,t,D)
                for p,w in pref.items():
                    assert read(p)==w; counts+=1
                N=read(()); lo=0
                for p,w in widths.items():
                    if w:
                        for u in set((lo,lo+w-1,lo+w//2)):
                            assert walk(d,N,u,read)==(p,lo,w,2*d); routes+=1
                    lo+=w
                assert lo==N
                assert walk(d,N,-1,read) is None and walk(d,N,N,read) is None; refusals+=2
                dense=step(dense)
    # Exhaustive finite tapes: first accepted root ticket has equal mass.
    for N in range(1,10):
        b=(N-1).bit_length(); B=1<<b
        for k in range(1,4):
            seen=Counter(draw(N,x,k)[0] for x in product(range(B),repeat=k))
            assert seen[None]==(B-N)**k
            assert all(seen[j]*N==B**k-(B-N)**k for j in range(N))
            tapes+=B**k
    assert draw(0,[],3)==(None,0) and draw(1,[],3)==(0,0)
    # Compact-only large depth, known eigenmode, with zero middle mass.
    d=40; t=8; fs=[((1,0,-1),)*d]; D=1
    N=count(fs,(),t,D)
    assert N==6**(2*d)*2**d*(3-d)**(2*t)
    read=lambda p:count(fs,p,t,D)
    for u,p in [(0,(0,)*d),(N-1,(2,)*d)]:
        assert walk(d,N,u,read)[0]==p; routes+=1
    print(f'PASS {counts} prefix counts, {routes} ticket routes, {refusals} range refusals, {tapes} exhaustive tapes; zero/unit and depth-40 controls')

def walk_bits(n,N,tape,read,advance=None):
    """One dyadic input cell; retain its prefix across native children.
    No denominator clearing, root rejection, or child RNG. A finite tape
    can refuse; return path (or None), consumed bits, child mass queries.
    """
    if N<=0:return None,0,0
    p=();lo=0;m=N;z=0;B=1;used=reads=0
    for _ in range(n):
        a,b=(read(p+(j,)) for j in (0,1));reads+=2
        assert 0<=a and 0<=b and a+b<=m
        c=lo+a;d=c+b
        while True:
            left=N*z;right=N*(z+1)
            if right<=c*B:j=0;m=a;break
            if left>=d*B:j=2;lo=d;m-=a+b;break
            if left>=c*B and right<=d*B:j=1;lo=c;m=b;break
            if used==len(tape):return None,used,reads
            bit=tape[used];assert bit in (0,1)
            z=2*z+bit;B*=2;used+=1
        p+=(j,)
        if advance is not None:advance(j)
        assert m>0 and lo*B<=N*z and N*(z+1)<=(lo+m)*B
    return p,used,reads


def check_interval():
    rng=Random(369);cases=tapes=refused=0
    for d in range(5):
        for _ in range(12):
            weights={p:Q(rng.randrange(7),rng.randrange(1,8)) for p in product(range(3),repeat=d)}
            pref=defaultdict(int)
            for p,w in weights.items():
                for k in range(d+1):pref[p[:k]]+=w
            N=pref[()]
            if not N:continue
            for K in (0,3,6,9):
                B=1<<K;counts=Counter()
                intervals=[];lo=0
                for p,w in weights.items():intervals.append((p,lo,lo+w));lo+=w
                for z in range(B):
                    bits=tuple((z>>i)&1 for i in reversed(range(K)))
                    p,u,q=walk_bits(d,N,bits,pref.__getitem__)
                    expected=next((p for p,a,b in intervals if a*B<=N*z and N*(z+1)<=b*B),None)
                    assert p==expected and u<=K and q<=2*d
                    counts[p]+=1;tapes+=1
                assert counts[None]<=sum(w>0 for w in weights.values())-1
                refused+=counts[None];cases+=1
    assert walk_bits(1,0,(),lambda p:0)==(None,0,0)
    print('PASS',cases,'distribution/cap cases',tapes,'exhaustive tapes',refused,'refusals')
    # Actual compact evaluator, not an expanded amplitude table.
    d=63;t=8;fs=[((1,0,-1),)*d];N=mass(fs,(),t)
    assert N==6**(2*d)*2**d*(3-d)**(2*t)
    from check_cut68_shared_cylinder import OnlineShell
    online=OnlineShell(fs,t)
    assert online.read(())==N
    p,b,q=walk_bits(d,N,(0,)*d,online.read,online.advance)
    assert online.queries==127
    print('depth63 online',online.queries,'reads',len(online.memo),'memo states',
          online.peak_prefix,'prefix keys',online.m.mul,'counted multiplications')
    # Check chosen adaptive routes against the existing stateless Cut73 mass.
    for d in range(1,5):
        for _ in range(5):
            fs=[tuple(tuple(Q(rng.randrange(-3,4),rng.randrange(1,4)) for _ in range(3)) for _ in range(d)) for _ in range(2)]
            online=OnlineShell(fs,2);N=online.read(())
            assert N==mass(fs,(),2)
            tape=tuple(rng.randrange(2) for _ in range(24))
            expected=walk_bits(d,N,tape,lambda p:mass(fs,p,2))
            got=walk_bits(d,N,tape,online.read,online.advance)
            assert expected==got and online.queries==1+got[2]
    # The d=63 assertion refers to the original large-depth route.
    d=63
    assert p==(0,)*d and b==d and q+1==127


if __name__=='__main__':
    main();check_interval()
