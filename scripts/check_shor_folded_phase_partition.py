"""Exact divisor partition and sign-free quadratic Gauss phase replay.
Classical CRT, odd prime-power reduction and dyadic parity cancellation.
No analytic square root or sign oracle; original rational-list arithmetic.
Finite public controls, not proof-kernel acceptance.
"""
from collections import Counter
from fractions import Fraction as Q
from math import gcd
from check_shor_native_general_cyclotomic import add, mul, scale, divide, build
from check_shor_native_all_order_family import construct, ONE


def divisor_partition(N):
    rows = {d: [k*(N//d) for k in range(1,d+1) if gcd(k,d)==1]
            for d in range(1,N+1) if N%d==0}
    assert sorted(x for row in rows.values() for x in row)==list(range(1,N+1))
    assert all(rows[d] for d in rows)
    for x in range(1,N+1):
        g=gcd(x,N);d=N//g;k=x//g
        assert gcd(k,d)==1 and k<=d and rows[d].count(x)==1
        assert g==gcd((N//d)*k,N)
    return {d:len(row) for d,row in rows.items()}


def factors(m):
    out=[];p=2
    while p*p<=m:
        e=0
        while m%p==0:m//=p;e+=1
        if e:out.append((p,e))
        p+=1
    if m>1:out.append((m,1))
    return out


class Phase:
    def __init__(self,M,p):
        self.M=M;self.p=p;self.stats=Counter();self.cache={}
    def root(self,a):
        a%=self.M
        if a not in self.cache:self.cache[a]=self.red(ONE+[Q(0)]*a)
        return self.cache[a]
    def red(self,a):return divide(self.p,a)[1]
    def times(self,a,b):return self.red(mul(a,b))
    def fold(self,terms):
        out=[]
        for t in terms:out=add(out,t)
        return out
    def raw(self,h):
        out=[Q(0)]*self.M
        for k,v in h.items():out[self.M-1-k%self.M]+=v
        while out and not out[0]:out.pop(0)
        return out
    def histogram(self,m,c):
        assert self.M%m==0
        return Counter((self.M//m*c*x*x)%self.M for x in range(m))
    def G(self,m,c):return self.red(self.raw(self.histogram(m,c)))
    def star(self,a):return self.fold(scale(self.root(-k),v) for k,v in enumerate(reversed(a)))
    def crt(self,u,v,c):
        m=u*v;assert gcd(u,v)==1 and self.M%m==0
        seen=Counter((v*a+u*b)%m for a in range(u) for b in range(v))
        assert seen==Counter(range(m))
        A=self.histogram(u,c*v);B=self.histogram(v,c*u);h=Counter()
        for a,va in A.items():
            for b,vb in B.items():h[(a+b)%self.M]+=va*vb
        assert h==self.histogram(m,c)
        out=self.times(self.G(u,c*v),self.G(v,c*u))
        assert out==self.G(m,c)
        self.stats['crt']+=1;return out
    def oddPrime(self,p,c):
        assert p>2 and factors(p)==[(p,1)] and gcd(p,c)==1
        residues={x*x%p for x in range(1,p)}
        assert len(residues)==(p-1)//2
        sign=(-1)**((p-1)//2)
        A=self.histogram(p,c);B=self.histogram(p,-c)
        if sign==1:
            assert {(-x)%p for x in residues}==residues and A==B
        else:
            assert not ({(-x)%p for x in residues}&residues)
            assert A+B==Counter({self.M//p*x:2 for x in range(p)})
            # Literal complete nontrivial character cycle, on the same carrier.
            assert self.fold(self.root(self.M//p*x) for x in range(p))==[]
        self.stats['odd_prime']+=1
        return self.G(p,c),sign
    def oddPower(self,p,e,c):
        if e==0:return ONE,1
        if e==1:return self.oddPrime(p,c)
        m=p**e;step=p**(e-1);h=self.M//m
        # x=r+j*p^(e-1). Inner sum is zero unless p divides r.
        terms=[]
        for r in range(step):
            actual=self.fold(self.root(h*c*(r+j*step)**2) for j in range(p))
            inner=self.fold(self.root(self.M//p*2*c*r*j) for j in range(p))
            assert actual==self.times(self.root(h*c*r*r),inner)
            assert inner==([Q(p)] if r%p==0 else [])
            terms.append(actual);self.stats['odd_inner']+=1
        lower,sign=self.oddPower(p,e-2,c)
        out=scale(lower,p)
        assert self.fold(terms)==out==self.G(m,c)
        assert sign==(-1)**((m-1)//2)
        self.stats['odd_power']+=1;return out,sign
    def odd(self,m,c):
        assert m%2 and gcd(m,c)==1
        fs=factors(m)
        if not fs:return ONE,1
        p,e=fs[0];u=p**e;v=m//u
        a,s=self.oddPower(p,e,c*v);b,t=self.odd(v,c*u)
        out=self.crt(u,v,c) if v>1 else a
        assert out==self.times(a,b)
        assert s*t==(-1)**((m-1)//2)
        assert self.star(out)==scale(out,s*t)
        return out,s*t
    def dyadic(self,e,c):
        m=2**e;h=self.M//m;assert e>=2 and c%2
        if e==2:
            out=scale(add(ONE,self.root(h*c)),2)
        elif e==3:
            out=scale(self.root(h*c),4)
        else:
            # Odd terms cancel under shift m/4; even terms repeat twice.
            odds=list(range(1,m,2));evens=list(range(0,m,2))
            assert sorted((x+m//4)%m for x in odds)==odds
            for x in odds:
                assert self.root(h*c*(x+m//4)**2)==scale(self.root(h*c*x*x),-1)
                self.stats['dyadic_pairs']+=1
            assert self.fold(self.root(h*c*x*x) for x in odds)==[]
            lower=self.dyadic(e-2,c);out=scale(lower,2)
            assert self.fold(self.root(h*c*x*x) for x in evens)==out
            self.stats['dyadic_recur']+=1
        assert out==self.G(m,c)
        assert out==self.times(self.root(self.M//4*c),self.star(out))
        self.stats['dyadic_phase']+=1;return out
    def phase(self):
        m=self.M;u=m&-m;v=m//u;e=u.bit_length()-1;assert e>=2
        a=self.dyadic(e,v);b,sign=self.odd(v,u)
        out=self.crt(u,v,1) if v>1 else a
        assert out==self.times(a,b)
        # i^v*(-1)^((v-1)/2) = i, independent of Gauss sign.
        assert scale(self.root(m//4*v),sign)==self.root(m//4)
        assert out==self.times(self.root(m//4),self.star(out))
        H=self.fold(self.root(x*x) for x in range(m//2))
        assert out==scale(H,2)
        assert H==self.times(self.root(m//4),self.star(H))
        # Actual literal difference polynomial and original quotient witness.
        h=Counter(x*x%m for x in range(m//2))
        reflected=Counter((m//4-x*x)%m for x in range(m//2))
        raw=add(self.raw(h),scale(self.raw(reflected),-1));q,r=divide(self.p,raw)
        assert not r and raw==mul(self.p,q)
        self.stats['phase_receipts']+=1
        return self.stats


def uniform_recurrence_controls():
    # Independent exact check of the exponent identities in the native
    # dyadic and odd-square proofs, including composite odd factors.
    from sympy import Poly, cyclotomic_poly, Symbol, ZZ
    x = Symbol('x')
    checks = Counter()
    for d in range(1, 13):
        for h in range(1, 6):
            M = 16*d*h; L = M//2
            for c in range(1, 12, 2):
                t = (c-1)//2
                for k in range(8*d):
                    assert h*c*(2*(4*d+k))**2-h*c*(2*k)**2 == c*(2*k+4*d)*M
                    assert h*c*(2*(k+8*d)+1)**2-h*c*(2*k+1)**2 == c*(2*(2*k+1)+16*d)*M
                    assert h*c*(2*(k+2*d)+1)**2-h*c*(2*k+1)**2 == L+(t+c*(k+d))*M
                    checks['dyadic_integer_identities'] += 3
    for p in (3, 5, 7, 9, 15):
        for d in range(1, 4):
            for h in (1, 2):
                M = p*p*d*h; step = p*d
                phi = Poly(cyclotomic_poly(M, x), x, domain=ZZ)
                for c in (1, 2, 4, 5):
                    if gcd(p, c) != 1:
                        continue
                    for r in range(step):
                        a = 2*c*r*step*h
                        assert (a % M == 0) == (r % p == 0)
                        for j in range(p):
                            assert h*c*(j*step+r)**2 == h*c*r*r+j*a+c*j*j*d*M
                            checks['odd_block_integer_identities'] += 1
                    lhs = Counter(h*c*k*k % M for k in range(p*p*d))
                    rhs = Counter((p*p*h*c*k*k) % M for k in range(d))
                    diff = lhs.copy(); diff.subtract({k:p*v for k,v in rhs.items()})
                    raw = Poly.from_dict({(k,):v for k,v in diff.items() if v}, x, domain=ZZ)
                    assert raw.rem(phi).is_zero
                    checks['odd_literal_polynomial_recurrences'] += 1
                    if p in (9, 15):
                        checks['composite_square_factor_cases'] += 1
    print('RECURRENCE', dict(checks), flush=True)
    return checks


def local_crt_phase_controls():
    # Independent exact checks of LocalCRT.split and phase-index
    # composition. No analytic evaluation and no supplied phase signs.
    stats=Counter()
    for a in range(1,16,2):
        for b in range(1,16,2):
            if gcd(a,b)!=1: continue
            m=a*b
            assert sorted((b*i+a*j)%m for i in range(a) for j in range(b))==list(range(m))
            stats['local_crt_bijections']+=1
            for h in (4,8,12):
                M=m*h; L=M//2
                u=(a-1)//2; v=(b-1)//2
                assert (L*(u+v+2*u*v)-L*u-L*v)%M==0
                for c in (0,1,2,3,5):
                    A=Counter(h*c*i*i%M for i in range(m))
                    B=Counter((b*h)*(b*c)*i*i%M for i in range(a))
                    C=Counter((a*h)*(a*c)*j*j%M for j in range(b))
                    out=Counter()
                    for i,ni in B.items():
                        for j,nj in C.items(): out[(i+j)%M]+=ni*nj
                    assert A==out
                    stats['local_crt_histograms']+=1
    for p in range(1,20,2):
        for d in range(1,20,2):
            t=(p-1)//2; s=(d-1)//2
            idx=s+2*t*(t+1)*d
            assert 2*idx+1==p*p*d and idx%2==s%2
            stats['odd_square_phase_indices']+=1
    # The remaining uniform prime theorem has these explicit finite
    # histogram controls; they are not a proof of the general theorem.
    for p in (3,5,7,11,13,17,19,23,29,31):
        for c in range(1,p):
            A=Counter(c*i*i%p for i in range(p))
            B=Counter(-c*i*i%p for i in range(p))
            if p%4==1: assert A==B
            else: assert A+B==Counter({i:2 for i in range(p)})
            stats['prime_histograms']+=1
    print('LOCAL CRT/PHASE',dict(stats),flush=True)
    return stats


def prime_histogram_and_descent_controls():
    # Finite independent controls of the mathematical selector and
    # weighted residue identities; no kernel acceptance or task run.
    from math import isqrt
    def prime(n):
        return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
    counts=Counter()
    def odd_step(q):
        assert q>0 and q%2
        if q==1:
            return ('one',)
        p=next(d for d in range(2,q+1) if q%d==0)
        assert prime(p) and p%2
        r=q//p
        if r==1:
            return ('prime',p)
        assert r%2 and p<q and r<q
        if r%p==0:
            d=r//p
            assert q==p*p*d and 0<d<q and d%2
            return ('square',p,d)
        assert q==p*r and gcd(p,r)==1
        return ('crt',p,r)
    def parity_tree(q):
        step=odd_step(q);counts[step[0]+'_nodes']+=1
        if step[0]=='one': s=1
        elif step[0]=='prime': s=(-1)**((step[1]-1)//2)
        elif step[0]=='square': s=parity_tree(step[2])
        else:s=parity_tree(step[1])*parity_tree(step[2])
        assert s==(-1)**((q-1)//2)
        return s
    for q in range(1,512,2):
        parity_tree(q);counts['odd_roots']+=1
    for p in range(3,98,2):
        if not prime(p): continue
        for c in range(1,p):
            a=Counter(c*x*x%p for x in range(p))
            b=Counter(-c*x*x%p for x in range(p))
            if p%4==1: assert a==b
            else: assert a+b==Counter({r:2 for r in range(p)})
            counts['histograms']+=1
            counts['residue_bins']+=p
            for f in (lambda r:r*r-3*r+7,lambda r:(-1)**r*(r+1),lambda r:int(r==0)):
                pos=sum(f(c*x*x%p) for x in range(p))
                neg=sum(f(-c*x*x%p) for x in range(p))
                if p%4==1: assert pos==neg
                else: assert pos+neg==2*sum(f(r) for r in range(p))
                counts['weighted_identities']+=1
    print('PRIME HISTOGRAM / DESCENT',dict(counts),flush=True)
    return counts


def main():
    prime_histogram_and_descent_controls()
    local_crt_phase_controls()
    uniform_recurrence_controls()
    table,_=construct(32)
    degree=build(128)
    assert all(table[k]==degree[k] for k in table)
    members=0
    for N in range(1,257):
        rows=divisor_partition(N);members+=N
        if N<=128:assert all(len(degree[d])-1==c for d,c in rows.items())
    print('DEGREE',256,'partitions;',members,'unique source coordinates; 128 literal degrees',flush=True)
    stats=Counter()
    for M in range(4,129,4):
        stats.update(Phase(M,degree[M]).phase())
        print('phase order',M,'PASS',flush=True)
    print('PASS',dict(stats),flush=True)
if __name__=='__main__':main()
