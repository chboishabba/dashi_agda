from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from random import Random

checks = 0

def span(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()-1
            if j in basis:
                row ^= basis[j]
            else:
                basis[j] = row
                break
    return tuple(basis.values())

def dual_obstruction(rows, S, E, n):
    # Row combinations which cancel every free coordinate, preserving the source parity.
    # Encode source parity in one extra output bit. 1 in this image is precisely failure.
    free = ((1<<n)-1) ^ (S|E)
    images = [(row&free)<<1 | ((row&S).bit_count()%2) for row in rows]
    v = 1
    for b in sorted(span(images), reverse=True):
        if v.bit_length() == b.bit_length():
            v ^= b
    return v == 0

rng = Random(369)
for n in range(2,9):
    for _ in range(200):
        S = 1 << rng.randrange(n)
        E = rng.randrange(1<<n) & ~S
        rows = [r for r in (rng.randrange(1<<n) for j in range(n+2)) if r.bit_count()%2 == 0]
        free = ((1<<n)-1) ^ (S|E)
        feasible = any((y&S)==S and (y&E)==0 and all((r&y).bit_count()%2==0 for r in rows) for y in range(1<<n))
        assert dual_obstruction(rows,S,E,n) == (not feasible); checks += 1
        # Also test a multiple-coordinate source.
        S = rng.randrange(1<<n); E = rng.randrange(1<<n)&~S
        feasible = any((y&S)==S and (y&E)==0 and all((r&y).bit_count()%2==0 for r in rows) for y in range(1<<n))
        assert dual_obstruction(rows,S,E,n) == (not feasible); checks += 1

# Strictly positive finite parity factor probability. Exact two-copy augmentation.
# A parity factor has weight k when its parity equals b, otherwise 1.
def pair_law(n, factors):
    states = range(1<<n)
    def wt(x):
        w=1
        for mask,b,k in factors:
            if (x&mask).bit_count()%2==b: w*=k
        return w
    weights=[wt(x) for x in states]; Z=sum(weights)
    for x,y in product(states,repeat=2):
        base=F(weights[x]*weights[y],Z*Z); diff=x^y
        acts=[]
        for mask,b,k in factors:
            row=mask&diff
            if row and row.bit_count()%2==0 and (x&mask).bit_count()%2==b:
                # At these unordered pairs both replicas favor the factor.
                acts.append((row,F(1)-F(1,k*k)))
            else:
                acts.append((0,F(0)))
        for bits in product((0,1),repeat=len(factors)):
            w=base; rows=[]
            for j,bit in enumerate(bits):
                row,p=acts[j]; w*=p if bit else 1-p
                if bit: rows.append(row)
            if w: yield x,y,bits,rows,w

def spin(x,j): return 1-2*((x>>j)&1)

# Full exterior prediction, including a nonlinear joint test and frustration.
factors=[(0b00011,0,2),(0b00110,1,3),(0b11110,0,2),(0b11001,1,2)]
S,E=0b00011,0b11000
mass=F(0); raw=F(0); gated=F(0); budget=F(0); fmean=F(0); fsq=F(0)
pred=defaultdict(F); den=defaultdict(F)
for x,y,bits,rows,w in pair_law(5,factors):
    f=lambda z: spin(z,0)+2*spin(z,0)*spin(z,1)
    g=lambda z: spin(z,3)*spin(z,4)+spin(z,3)
    df=f(x)-f(y); dg=g(x)-g(y)
    bad=dual_obstruction(rows,S&(x^y),E&(x^y),5)
    mass+=w; raw+=w*df*dg; gated+=w*df*dg*bad; budget+=w*df*df*bad
    fmean+=w*f(x); fsq+=w*f(x)**2
    pred[x&E]+=w*f(x); den[x&E]+=w
assert mass==1 and raw==gated; checks+=2
v=sum(pred[k]**2/den[k] for k in pred)-fmean*fmean
assert 0<=v<=budget/2<=fsq-fmean*fmean; checks+=1

# Reflection-paired gates on a four-cycle: positive half 0-1-2,
# negative half 0-3-2, A=(0,2), E=(2), switch (0,1,3).
# Opposite half crossing factors are indexed 1 and 2.
for k in (2,3,5,9):
    factors=[(0b0011,0,k),(0b0110,0,k),(0b1100,0,k),(0b1001,0,k)]
    d=defaultdict(F); pp=defaultdict(F); pm=defaultdict(F)
    ff=defaultdict(F); ee=defaultdict(F); jj=defaultdict(F)
    joint=defaultdict(F); refl=F(0); cov=F(0); gcov=F(0)
    for x,y,bits,rows,w in pair_law(4,factors):
        key=(x&5,y&5); df=spin(x,1)-spin(y,1); dr=spin(x,3)-spin(y,3)
        plus,minus=bits[1],bits[2]; fail=bool(plus or minus)
        dg=spin(x,2)-spin(y,2)
        d[key]+=w; pp[key]+=w*plus; pm[key]+=w*minus; joint[key]+=w*plus*minus
        ff[key]+=w*df; ee[key]+=w*df*plus; jj[key]+=w*df*fail
        refl+=w*df*dr*plus*minus; cov+=w*df*dg; gcov+=w*df*dg*fail
    norm=F(0); bound=F(0); en=F(0)
    for key,D in d.items():
        p=pp[key]/D; f=ff[key]/D; e=ee[key]/D; j=jj[key]/D
        assert pp[key]==pm[key] and joint[key]/D==p*p; checks+=2
        assert j==p*f+(1-p)*e; checks+=1
        assert j*j<=p*f*f+(1-p)*e*e; checks+=1
        norm+=D*j*j; bound+=D*(p*f*f+(1-p)*e*e); en+=D*e*e
    assert en==refl and cov==gcov and norm<=bound; checks+=3
    # centered spin test on the single binary exterior exactly spans L2_0.
    assert (cov/2)**2<=norm/2; checks+=1
# Rare but almost perfectly correlated source and exterior: unconditional
# active-connection probability tends to zero but the relative angle tends to one.
for n in range(4,41):
    a=F(1,2**n); p11=a; p01=p10=a*a; p00=1-a-2*a*a
    q=p11+p10; cov=p00*p11-p01*p10; var=q*(1-q)
    bad=2*cov
    assert 0<bad<2*a; checks+=1
    assert 0<cov/var<1; checks+=1
    assert 1-cov/var==a*a/var; checks+=1
    assert cov/var>=1-2*a; checks+=1
print(f'PASS {checks} exact rational/integer controls')
