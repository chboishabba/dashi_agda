"""Exact phase PD ideal repair at J=6, p=5, weights 1 and 2.
Brox CP087-O / RA220, AMMN 2003.12541. Companion to periodic owner.
This repairs the phase relation module, not a filtered syntomic comparison.
"""
from math import comb, factorial
from random import Random

J=6
ZERO=(0,)*J
ONE=(1,)+(0,)*(J-1)

def gamma(j):return tuple(int(i==j) for i in range(J))
def add(a,b,m):return tuple((x+y)%m for x,y in zip(a,b))
def scale(a,k,m):return tuple(k*x%m for x in a)
def mul(a,b,m):
    return tuple(sum(comb(n,i)*a[i]*b[n-i] for i in range(n+1))%m for n in range(J))
def power(a,k,m):
    r=ONE
    for _ in range(k):r=mul(r,a,m)
    return r

def phi_gamma(j,m):
    # Compute in integers, with enough precision BEFORE factorial division.
    fphi=tuple(0 if k==0 else comb(5,k)*factorial(k) for k in range(J))
    q=factorial(j);a=power(fphi,j,m*q)
    assert all(x%q==0 for x in a)
    return tuple(x//q for x in a)
def phi(a,m):
    return tuple(sum(a[j]*phi_gamma(j,m)[i] for j in range(J))%m for i in range(J))
def divided(a,w,m):
    q=5**w;b=phi(a,m*q)
    assert all(x%q==0 for x in b)
    return tuple(x//q for x in b)

def section(b,w,m):
    """Additive splitting onto I_w=(gamma_w, gamma_5), w=1,2."""
    assert not any(b[:w])
    a=[0]*J;c=[0]*J
    for i in range(w,5):a[i-w]=b[i]*pow(comb(i,w),-1,m)%m
    c[0]=b[5]%m
    return tuple(a),tuple(c)
def aug(x,w,m):return add(mul(gamma(w),x[0],m),mul(gamma(5),x[1],m),m)
def pair_add(x,y,m):return tuple(add(a,b,m) for a,b in zip(x,y))
def pair_scale(x,k,m):return tuple(scale(a,k,m) for a in x)
def pair_mul(x,a,m):return tuple(mul(b,a,m) for b in x)

def syzygies(w,m):
    # Unit output pivots through degree four; pure fifth needs the extra cell.
    yield (gamma(5-w),scale(ONE,-comb(5,w),m))
    for i in range(6-w,6):yield gamma(i),ZERO
    yield ZERO,gamma(1)
    yield ZERO,gamma(5)

def reconstruct_kernel(x,w,m):
    """Explicit R-linear generation of every kernel vector, no Smith search."""
    assert aug(x,w,m)==ZERO
    a,b=x;first=list(syzygies(w,m));out=pair_scale(first[0],a[5-w],m)
    for j in range(6-w,6):out=pair_add(out,pair_scale((gamma(j),ZERO),a[j],m),m)
    for j in range(1,5):
        out=pair_add(out,(ZERO,scale(mul(gamma(1),gamma(j-1),m),b[j]*pow(j,-1,m),m)),m)
    out=pair_add(out,(ZERO,scale(gamma(5),b[5],m)),m)
    assert out==x
    return out

def lift_generators(w,m):
    """Integral semilinear phi/p^w on the phase ideal's free cover."""
    return section(divided(gamma(w),w,m),w,m),section(divided(gamma(5),w,m),w,m)
def lift(x,w,m):
    u,v=lift_generators(w,m)
    return pair_add(pair_mul(u,phi(x[0],m),m),pair_mul(v,phi(x[1],m),m),m)

def check():
    rng=Random(369);counts=dict(section=0,kernel=0,phi=0,mult=0,periodic=0)
    for m in (5,25,125):
        for w in (1,2):
            for j in range(w,6):
                assert aug(section(gamma(j),w,m),w,m)==gamma(j);counts['section']+=1
            for k in syzygies(w,m):
                assert aug(k,w,m)==ZERO;assert lift(k,w,m)==(ZERO,ZERO);counts['kernel']+=2
            for i in range(J):
                for j in range(J):
                    assert phi(mul(gamma(i),gamma(j),m),m)==mul(phi(gamma(i),m),phi(gamma(j),m),m);counts['mult']+=1
                for x in ((gamma(i),ZERO),(ZERO,gamma(i))):
                    assert aug(lift(x,w,m),w,m)==divided(aug(x,w,m),w,m);counts['phi']+=1
            for _ in range(100):
                x=tuple(tuple(rng.randrange(m) for _ in range(J)) for _ in range(2))
                a=aug(x,w,m);s=section(a,w,m)
                assert aug(s,w,m)==a;counts['section']+=1
                k=pair_add(x,pair_scale(s,-1,m),m)
                reconstruct_kernel(k,w,m);counts['kernel']+=1
                assert lift(k,w,m)==(ZERO,ZERO);counts['kernel']+=1
                assert aug(lift(x,w,m),w,m)==divided(a,w,m);counts['phi']+=1
                assert lift(x,w,m)==lift(s,w,m);counts['phi']+=1
            # Explicit old -> new lift difference, paid by a degree-two syzygy.
            if w==1:
                C=tuple(comb(5,j+1)*factorial(j)%m if j<5 else 0 for j in range(J))
                old=(C,ZERO);new=pair_scale(lift_generators(1,m)[0],5,m)
                s=next(syzygies(1,m))
                assert pair_add(old,pair_scale(new,-1,m),m)==pair_scale(s,24,m);counts['periodic']+=1
                # phi_new(dy) - d(phi_old(y)) = 24*Z^(5g)*s;
                # adjoining u with du=s gives phi_new(y)=L*y+24*Z^(5g)*u.
                for z in (1,2,5,7,11):
                    for g in (5,25):
                        D=pair_scale(pair_add(old,pair_scale(new,-1,m),m),pow(z,5*g,m),m)
                        assert D==pair_scale(s,24*pow(z,5*g,m),m);counts['periodic']+=1
    # At the actual target: weight-one phi/p has an independent gamma5 cell.
    assert lift_generators(1,125)[0][1][0]==24
    assert lift_generators(2,125)[0][1][0]==100
    print('PASS',sum(counts.values())+2,counts,'and 2 actual J=6 coefficient controls')
    print('weight 1 lift',lift_generators(1,125)[0])
    print('weight 2 lift',lift_generators(2,125)[0])

if __name__=='__main__':check()
