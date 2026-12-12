"""Exact auxiliary period fields, primary generators and infinity lattice.
DASHI research reference of OpenAI Oct 4 2026, §§3–4, 8.
No oracle for unknown roots; supplied smaller-degree factor is an explicit input.
"""
from math import isqrt
from check_grh_field_acquisition import mul, divrem, sub, mpow
from check_grh_shoup_constructor import valuation
from check_grh_large_characteristic import partial_factor


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def auxiliary(p,q,cap):
    for l in range(12*q+1,cap+1,12*q):
        if l!=p and prime(l) and pow(p,(l-1)//q,l)!=1:return l
    return None


class PeriodField:
    """Basis of sums of T^a over cosets of H in the literal Phi_l quotient."""
    def __init__(self,p,q,l):
        assert prime(q) and prime(l) and p!=l and (l-1)%(12*q)==0
        assert pow(p,(l-1)//q,l)!=1
        self.p,self.q,self.l=p,q,l
        H={pow(a,q,l) for a in range(1,l)}; unseen=set(range(1,l)); self.cosets=[]
        while unseen:
            a=min(unseen); C={a*h%l for h in H}; self.cosets.append(C); unseen-=C
        assert len(self.cosets)==q
        self.one=tuple([p-1]*q)
        self.basis=[tuple(int(i==j) for i in range(q)) for j in range(q)]
        self.table=[]
        for A in self.cosets:
            row=[]
            for B in self.cosets:
                c=[0]*l
                for a in A:
                    for b in B:c[(a+b)%l]+=1
                assert all(len({c[a] for a in C})==1 for C in self.cosets)
                row.append(tuple((c[min(C)]-c[0])%p for C in self.cosets))
            self.table.append(row)
        self.perm=[next(j for j,D in enumerate(self.cosets) if {p*a%l for a in C}==D) for C in self.cosets]
        j=0; seen=set()
        while j not in seen:seen.add(j);j=self.perm[j]
        assert j==0 and len(seen)==q

    def frob(self,a,k=1):
        for _ in range(k%self.q):
            b=[0]*self.q
            for i,j in enumerate(self.perm):b[j]=a[i]
            a=tuple(b)
        return a

    def times(self,a,b):
        return tuple(sum(a[i]*b[j]*self.table[i][j][k] for i in range(self.q) for j in range(self.q))%self.p for k in range(self.q))

    def primary_two(self):
        assert self.q==2 and self.p%2
        b=self.basis[0]; v=tuple((x-y)%self.p for x,y in zip(b,self.frob(b)))
        c=self.times(v,v); assert c[0]==c[1] and c[0]
        c=-c[0]%self.p; assert pow(c,(self.p-1)//2,self.p)==self.p-1
        s=valuation(self.p-1,2); return pow(c,(self.p-1)//2**s,self.p)

    def primary_odd(self,f):
        p,q=self.p,self.q; d=len(f)-1; Q=p**d; z=divrem([0,1],f,p)[1]
        assert q>2 and d>=1 and (q-1)%d==0 and pow(p,d,q)==1
        assert mpow(z,q,f,p)==[1] and z!=[1]
        def kmul(a,b):return divrem(mul(a,b,p),f,p)[1]
        def kadd(a,b):return sub(a,[-x for x in b],p)
        def scale(a,k):return [[x*k%p for x in a[i]] for i in range(q)]
        def const(a):return scale([a]*q,p-1)
        def zero():return [[] for _ in range(q)]
        def add(a,b):return [kadd(x,y) for x,y in zip(a,b)]
        def times(a,b):
            c=zero()
            for i in range(q):
                for j in range(q):
                    v=kmul(a[i],b[j])
                    for k,t in enumerate(self.table[i][j]):c[k]=kadd(c[k],[x*t%p for x in v])
            return c
        def power(a,n):
            r=const([1])
            while n:
                if n&1:r=times(r,a)
                n>>=1
                if n:a=times(a,a)
            return r
        # Eigenvector projection: sum z^(-i) Frob_Q^i(b), over K.
        u=zero(); b=self.basis[0]; zi=[1]; zinv=mpow(z,q-1,f,p)
        for i in range(q):
            u=add(u,[[x*c%p for x in zi] if c else [] for c in self.frob(b,d*i)])
            zi=kmul(zi,zinv)
        assert any(u) and power(u,Q)==times(const(z),u)
        s=valuation(Q-1,q); assert s>0
        w=power(u,(Q**q-1)//q**(s+1)); w=power(w,q)
        assert all(a==w[0] for a in w)
        omega=[-x%p for x in w[0]]
        assert mpow(omega,q**s,f,p)==[1] and mpow(omega,q**(s-1),f,p)!=[1]
        return omega


def lam(w):return tuple(w[i]-w[i-1] for i in range(len(w)))


def divide(w):
    """Unique integral augmentation-lattice inverse, or None."""
    assert sum(w)==0
    q=len(w); a=[0]
    for i in range(1,q):a.append(a[-1]+w[i])
    if sum(a)%q:return None
    v=tuple(x-sum(a)//q for x in a)
    assert sum(v)==0 and lam(v)==w
    return v


def infinity_chain(q,N):
    assert prime(q) and N>=q and N%q==0
    r=valuation(N,q); m=1+(q-1)*r
    w=(-N,N)+tuple([0]*(q-2)); chain=[w]
    for _ in range(m-1):
        w=divide(w); assert w is not None; chain.append(w)
    assert divide(w) is None and m<=q**r<=N
    return chain


def main():
    import sympy as S
    X=S.Symbol('X'); fields=two=odd=held=0
    for p in (11,13,17,97,257,65537,2305843009213693951):
        l=auxiliary(p,2,10000); assert l is not None
        U=PeriodField(p,2,l); u=U.primary_two(); two+=1; fields+=1
        s=valuation(p-1,2); assert pow(u,2**s,p)==1 and pow(u,2**(s-1),p)==p-1
        for q in (3,5,7):
            if p<=q:continue
            l=auxiliary(p,q,10000); assert l is not None
            U=PeriodField(p,q,l); fields+=1
            # Prior partial factorer is invoked only on the smaller degree q-1.
            known,holds=partial_factor([1]*q,p,u)
            if not known:held+=1;continue
            f=min(known); assert S.Poly.from_list(list(reversed(f)),X,modulus=p).is_irreducible
            omega=U.primary_odd(f); assert omega; odd+=1
    chains=0; levels=0
    for q in (2,3,5,7,11,13,17,19):
        for N in range(q,1001,q):
            C=infinity_chain(q,N); chains+=1;levels+=len(C)
    assert auxiliary(17,3,36) is None
    print(f'PASS fields={fields} binary={two} odd_primary={odd} held={held} lattice_chains={chains} levels={levels}')


if __name__=='__main__':main()
