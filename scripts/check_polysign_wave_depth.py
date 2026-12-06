"""Independent exact reference: cyclic ring towers and higher-order wave residuals."""
from itertools import product
from random import Random


def chart(x):
    return tuple(a-x[0] for a in x[1:])


def conv(x,y):
    n=len(x)
    return tuple(sum(x[i]*y[(k-i)%n] for i in range(n)) for k in range(n))


def fold(x,n):
    assert len(x)%n==0
    return tuple(sum(x[i::n]) for i in range(n))


def eadd(x,y):
    return x[0]+y[0],x[1]+y[1]


def escale(a,x):
    return a*x[0],a*x[1]


roots=((1,0),(0,1),(-1,-1))


def spectral_relation(k,s,r):
    out=(0,0)
    for x in product(range(3),repeat=k):
        if sum(x)%3==s:
            out=eadd(out,roots[-sum(a*b for a,b in zip(x,r))%3])
    return out


rng=Random(369)
fold_checks=0
for n,m in ((2,4),(2,6),(3,6),(3,9),(4,12),(5,15),(6,18),(9,27),(9,81)):
    for _ in range(32):
        x=tuple(rng.randrange(-4,5) for _ in range(m))
        y=tuple(rng.randrange(-4,5) for _ in range(m))
        assert fold(conv(x,y),n)==conv(fold(x,n),fold(y,n))
        assert chart(fold(tuple(a+7 for a in x),n))==chart(fold(x,n))
        assert chart(fold((0,*chart(x)),n))==chart(fold(x,n))
        fold_checks+=1
composition=0
for a,b,c in ((2,4,12),(3,9,27),(3,9,81),(5,15,45)):
    for _ in range(32):
        x=tuple(rng.randrange(-5,6) for _ in range(c))
        assert fold(fold(x,b),a)==fold(x,a)
        composition+=1
# Ordinary coefficient truncation is not the cyclic quotient ring map.
x=(0,0,1); y=(0,1,0)
assert chart(conv(x,y))[:-1]!=chart(conv(x[:-1],y[:-1]))
# Every proper marginal of a sum class is full; the nonconstant diagonal
# Fourier characters distinguish the class, despite identical marginals.
wave_checks=0
for k in range(1,6):
    for s in range(3):
        for r in product(range(3),repeat=k):
            expected=escale(3**(k-1),roots[-r[0]*s%3]) if len(set(r))==1 else (0,0)
            assert spectral_relation(k,s,r)==expected
            wave_checks+=1
# The normalized next-depth relation marginal is independent of its sum class.
marginals=0
for k in range(1,7):
    for s in range(3):
        counts={x:0 for x in product(range(3),repeat=k)}
        for x in product(range(3),repeat=k+1):
            if sum(x)%3==s:
                counts[x[:-1]]+=1
        assert set(counts.values())=={1}
        marginals+=1
print(f'PASS {fold_checks} cyclic fold products, {composition} fold compositions, {wave_checks} exact spectral coefficients, {marginals} next-depth marginals, prefix multiplication counterexample')
