"""Finite Fontaine--Messing producer for the actual monic bar presentation.
Donors: Brox CP087-O/RA224; AMMN On the Beilinson fiber square, 5.1,5.2,6.22.
Sparse PD basis, exact mod 5^N arithmetic; no Hodge-only approximation.
The self-test uses disclosed small and low-contact chart fixtures, not the
full marked syntomic nonmembership calculation. No automatic kernel claim.
"""
from functools import lru_cache
from itertools import product, combinations
from math import comb, factorial
from random import Random


def vp(n, p=5):
    if n == 0: raise ValueError('zero valuation')
    n = abs(n); v = 0
    while n % p == 0: v += 1; n //= p
    return v


def cutoff(N, weight=2):
    if N < 1 or not 0 <= weight <= 3: raise ValueError('scope: p=5, weight <=3')
    # d-v_5(d!) can decrease at powers of five; scan to a proven envelope.
    bound=(4*(N+weight)+2)//3
    return 1+max(d for d in range(bound) if d-vp(factorial(d))<N+weight)


def add(A,B,s=1):
    C=A.copy()
    for k,v in B.items():
        C[k]=C.get(k,0)+s*v
        if not C[k]: del C[k]
    return C


def scale(A,s): return {k:s*v for k,v in A.items() if s*v}


class PD:
    """Triangular monic relations x_i**m_i = u_i(x_0,...,x_{i-1}).
    u_i: sparse integral polynomial in the full variable tuple. The PD basis
    is x^e gamma_a(f), 0<=e_i<m_i, sum(a)<J. Forms use total Hodge degree.
    Internally retain N+weight digits for divided Frobenius; no p-division
    of a residue at insufficient precision. Input constants must supply digits.
    """
    def __init__(self, degrees, rhs, N, J=None, weight=2):
        self.m=tuple(degrees); self.n=len(self.m); self.u=tuple(rhs)
        self.N=N; self.w=weight; self.J=cutoff(N,weight) if J is None else J
        if self.J<cutoff(N,weight): raise ValueError('insufficient cutoff')
        self.mod=5**(N+weight); self.out=5**N
        self.z=(0,)*self.n
        assert len(rhs)==self.n and all(m>0 for m in self.m)
        for i,u in enumerate(rhs):
            assert all(len(e)==self.n and all(x>=0 for x in e) and not any(e[i:]) for e in u)

    def clean(self,A,mod=None):
        mod=self.mod if mod is None else mod
        return {k:v%mod for k,v in A.items() if v%mod}

    def trim(self,A,q=0): return {k:v for k,v in A.items() if sum(k[1])+q<self.J}
    def one(self): return {(self.z,self.z):1}
    def const(self,c): return self.clean(scale(self.one(),c))
    def unitvec(self,i,a=1): return tuple(a if j==i else 0 for j in range(self.n))
    def gamma(self,i,a):
        return {(self.z,self.unitvec(i,a)):1} if a<self.J else {}

    @lru_cache(maxsize=32768)
    def reduce(self,e,a):
        if sum(a)>=self.J: return {}
        i=next((i for i in range(self.n-1,-1,-1) if e[i]>=self.m[i]),None)
        if i is None: return {(e,a):1}
        # Batch all full powers of this variable. x_i^(t*m_i)=(u_i+f_i)^t.
        t,b=divmod(e[i],self.m[i]); e=list(e); e[i]=b; e=tuple(e)
        R={}
        # u_i may be a polynomial, but the actual pre-W chart has one term.
        if len(self.u[i])<=1:
            ue,uc=next(iter(self.u[i].items()),(self.z,0))
            for j in range(min(t,self.J-1-sum(a))+1):
                power=t-j
                if not uc and power: continue
                ee=tuple(x+power*y for x,y in zip(e,ue)); aa=list(a);aa[i]+=j
                s=comb(t,j)*pow(uc,power,self.mod)*factorial(j)*comb(a[i]+j,j)
                R=add(R,self.reduce(ee,tuple(aa)),s)
            return self.clean(R)
        # General triangular polynomial, used for optional W relation.
        e=list(e);e[i]+=self.m[i]*(t-1);e=tuple(e)
        for ue,uc in self.u[i].items(): R=add(R,self.reduce(tuple(x+y for x,y in zip(e,ue)),a),uc)
        aa=list(a);aa[i]+=1
        return self.clean(add(R,self.reduce(e,tuple(aa)),aa[i]))

    def mon(self,e): return self.reduce(tuple(e),self.z)
    def var(self,i): return self.mon(self.unitvec(i))
    def poly(self,P):
        R={}
        for e,v in P.items():R=add(R,self.mon(e),v)
        return self.clean(R)
    def mul(self,A,B):
        R={}
        for (e,a),v in A.items():
            for (f,b),w in B.items():
                ab=tuple(x+y for x,y in zip(a,b))
                if sum(ab)>=self.J: continue
                s=v*w
                for x,y in zip(a,b): s=s*comb(x+y,x)%self.mod
                R=add(R,self.reduce(tuple(x+y for x,y in zip(e,f)),ab),s)
        return self.clean(R)
    def pow(self,A,k):
        assert k>=0
        R=self.one()
        while k:
            if k&1:R=self.mul(R,A)
            k//=2
            if k:A=self.mul(A,A)
        return R
    def partial_poly(self,P,i):
        R={}
        for e,v in P.items():
            if e[i]:
                f=list(e);f[i]-=1;R[tuple(f)]=v*e[i]
        return self.poly(R)
    @lru_cache(maxsize=1024)
    def df(self,i,j):
        R=scale(self.mon(self.unitvec(i,self.m[i]-1)),self.m[i]) if i==j else {}
        return self.clean(add(R,self.partial_poly(self.u[i],j),-1))
    def deriv(self,A,j):
        R={}
        for (e,a),v in A.items():
            if e[j]:
                f=list(e);f[j]-=1;R=add(R,self.reduce(tuple(f),a),v*e[j])
            for i,ai in enumerate(a):
                if ai:
                    b=list(a);b[i]-=1;R=add(R,self.mul({(e,tuple(b)):1},self.df(i,j)),v)
        return self.clean(R)
    def form(self,A,I=()): return {(tuple(I),e,a):v for (e,a),v in self.trim(A,len(I)).items()}
    def d(self,F):
        R={}
        for (I,e,a),v in F.items():
            for j in range(self.n):
                if j in I:continue
                sign=(-1)**sum(i<j for i in I)
                J=tuple(sorted((j,)+I))
                R=add(R,self.form(self.deriv({(e,a):v},j),J),sign)
        return self.clean(R)
    @lru_cache(maxsize=1024)
    def phi_f_over_p(self,i):
        U=self.poly(self.u[i]); U5=self.poly({tuple(5*x for x in e):v for e,v in self.u[i].items()})
        # Need U^5-phi(U) at one extra p digit; for the actual monomial
        # rhs (including constants) the difference is a scalar multiple.
        if len(self.u[i])<=1:
            e,v=next(iter(self.u[i].items()),(self.z,0)); assert (v**5-v)%5==0
            R=scale(self.mon(tuple(5*x for x in e)),(v**5-v)//5)
        else:
            # Exact polynomial expansion, before modular reduction.
            def pm(A,B):
                C={}
                for a,v in A.items():
                    for b,w in B.items():
                        e=tuple(x+y for x,y in zip(a,b)); C[e]=C.get(e,0)+v*w
                return C
            P={self.z:1}
            for _ in range(5):P=pm(P,self.u[i])
            P=add(P,{tuple(5*x for x in e):v for e,v in self.u[i].items()},-1)
            assert all(v%5==0 for v in P.values());R=self.poly({e:v//5 for e,v in P.items()})
        for j in range(1,6):
            num=comb(5,j)*factorial(j);assert num%5==0
            R=add(R,self.mul(self.pow(U,5-j),self.gamma(i,j)),num//5)
        return self.clean(R)
    def phi(self,F,divide=0):
        assert 0<=divide<=self.w
        R={}
        for (I,e,a),v in F.items():
            ee=list(5*x for x in e)
            for i in I:ee[i]+=4
            A=self.mon(ee); valuation=len(I);unit=1
            for i,j in enumerate(a):
                if not j:continue
                f=factorial(j); t=vp(f); valuation+=j-t
                unit=unit*pow(f//5**t,-1,self.mod)%self.mod
                A=self.mul(A,self.pow(self.phi_f_over_p(i),j))
            if valuation<divide:raise ValueError('input outside divided-Frobenius filtration')
            R=add(R,self.form(A,I),v*unit*pow(5,valuation-divide,self.mod))
        return self.clean(R)
    def basis(self,q,fil=0):
        for I in combinations(range(self.n),q):
            def multi(i,left,prefix):
                if i==self.n:
                    if sum(prefix)+q>=fil:yield prefix
                    return
                for a in range(left+1):yield from multi(i+1,left-a,prefix+(a,))
            if q>=self.J:continue
            for a in multi(0,self.J-1-q,()):
                for e in product(*(range(m) for m in self.m)):yield (I,e,a)
    def fm_column(self,side,key):
        """Sparse column of d on fib(phi/5^w-can). side 0=filtered,1=target shifted."""
        F={key:1}
        if side==0:
            if sum(key[2])+len(key[0])<self.w:raise ValueError('outside Fil^weight')
            R={(0,k):v for k,v in self.d(F).items()}
            R.update({(1,k):v for k,v in self.clean(add(self.phi(F,self.w),F,-1),self.out).items()})
        else:R={(1,k):-v for k,v in self.d(F).items()}
        return self.clean(R,self.out)


class Map:
    """Monomial coordinate map; each source relation maps to factor*one target relation or 0.
    The bar/precision constructions below give these factors by polynomial identities.
    """
    def __init__(self,A,B,variables,relations):
        self.A=A;self.B=B;self.vars=variables;self.rel=relations
        assert A.N==B.N and A.J==B.J and A.w==B.w
    def apply(self,F):
        B=self.B; R={}
        for (I,e,a),v in F.items():
            x=[0]*B.n
            for j,t in enumerate(e):
                for i,u in enumerate(self.vars[j]):x[i]+=t*u
            C=B.mon(x)
            for j,t in enumerate(a):
                if t:
                    r=self.rel[j]
                    if r is None:C={};break
                    i,f=r;C=B.mul(C,B.mul(B.pow(f,t),B.gamma(i,t)))
            forms={():C}
            for j in I:
                new={}
                for K,A in forms.items():
                    for i,u in enumerate(self.vars[j]):
                        if not u or i in K:continue
                        ex=list(self.vars[j]);ex[i]-=1
                        L=tuple(sorted(K+(i,)));sign=(-1)**sum(k>i for k in K)
                        new[L]=B.clean(add(new.get(L,{}),B.mul(A,B.mon(ex)),sign*u))
                forms=new
            for I0,A in forms.items():R=add(R,B.form(A,I0),v)
        return B.clean(R)


# D is specified by its complete triangular monic relation list; no discarded roots.
# The marked inverse row has Z=r^v*V, here indices r_index,V_index supplied explicitly.
class Overlap:
    def __init__(self,base_degrees,base_rhs,r_index,V_index,v,N,weight=2):
        self.m=tuple(base_degrees);self.u=tuple(base_rhs);self.r=r_index;self.V=V_index
        self.v=v;self.N=N;self.w=weight;self.J=cutoff(N,weight)
    @lru_cache(maxsize=64)
    def chart(self,g,n):
        b=len(self.m);l=b+1+n;z=[0]*l;z[self.r]=self.v;z[self.V]+=1
        rhs=[{e+(0,)*(l-b):a for e,a in P.items()} for P in self.u]
        rhs+=[{(0,)*l:1}]+[{tuple(g*x for x in z):1} for _ in range(n)]
        return PD(self.m+(g,)*(1+n),rhs,self.N,self.J,self.w)
    def Z(self,B):
        z=[0]*B.n;z[self.r]=self.v;z[self.V]+=1;return tuple(z)
    def face(self,g,n,i):
        assert 0<=i<=n and n>=1
        A,B=self.chart(g,n),self.chart(g,n-1);t=len(self.m)
        variables=[B.unitvec(j) for j in range(t+1)];relations=[(j,B.one()) for j in range(t+1)]
        for j in range(n):
            if (i==0 and j==0) or (i==n and j==n-1):
                e=list(self.Z(B))
                if i==n:e[t]+=1
                variables.append(tuple(e));relations.append(None if i==0 else (t,B.mon(tuple(g*x for x in self.Z(B)))))
            else:
                q=j-(j>=i); idx=t+1+q
                variables.append(B.unitvec(idx));relations.append((idx,B.one()))
        return Map(A,B,variables,relations)
    def degeneracy(self,g,n,i):
        assert 0<=i<=n
        A,B=self.chart(g,n),self.chart(g,n+1);t=len(self.m)
        indices=list(range(t+1))+[t+1+j+(j>=i) for j in range(n)]
        return Map(A,B,[B.unitvec(j) for j in indices],[(j,B.one()) for j in indices])
    def precision(self,G,h,n):
        assert G%h==0
        A,B=self.chart(G,n),self.chart(h,n);t=len(self.m);k=G//h
        rel=[(j,B.one()) for j in range(t)]
        for j in range(t,B.n):
            z=B.z if j==t else self.Z(B);C={}
            for i in range(k):
                e=list(h*(k-1-i)*x for x in z);e[j]+=h*i;C=add(C,B.mon(e))
            rel.append((j,B.clean(C)))
        return Map(A,B,[B.unitvec(j) for j in range(B.n)],rel)
    def primitive_candidate(self,g,C1):
        """FM log/cup representative on B_0. The comparison normalization
        to the original syntomic Kummer symbol must be checked independently.
        Return a genuine finite FM cycle at coefficient g, not a Hodge vector.
        """
        A=self.chart(g,0);t=len(self.m);Z=A.mon(self.Z(A));one=A.one()
        # Geometric doubling, valid as Z is nilpotent in the truncated PD ring mod p^N.
        uinv,term=one,Z
        for _ in range(32):
            if not term:break
            uinv=A.mul(uinv,A.clean(add(one,term)));term=A.mul(term,term)
        else:raise ArithmeticError('inverse U did not terminate')
        U=A.clean(add(one,Z,-1));assert A.mul(U,uinv)==one
        # dlog U and log(phi(U)/U^5)/5, with exact p-adic scalar coefficients.
        form={}
        for i in range(A.n):form=add(form,A.form(A.mul(uinv,A.deriv(U,i)),(i,)))
        form=A.clean(form)
        R={}
        for j,c in ((1,1),(2,-2),(3,2),(4,-1)):R=add(R,A.pow(Z,j),c)
        b=A.mul(A.clean(R),A.pow(uinv,5));l={}
        for j in range(1,2*(A.N+A.w+3)):
            u=vp(j);c=pow(5,j-1-u,A.mod)*pow(j//5**u,-1,A.mod)
            l=add(l,A.pow(b,j),(-1)**(j+1)*c)
        l=A.clean(l)
        # log(T^g) = log(1+f_T) in the PD envelope. The coefficient
        # boundary is g*dlog(T); the log is a fixed point of phi/5.
        L={}
        for j in range(1,A.J):L=add(L,A.gamma(t,j),(-1)**(j+1)*factorial(j-1))
        L=A.clean(L)
        q={}
        for (I,e,a),v in form.items():
            q=add(q,A.form(A.mul(L,{(e,a):v}),I))
        # fibre cup convention: second coordinate can(L)*log ratio.
        r=A.form(A.mul(L,l))
        F={(0,0,k):4*C1*v for k,v in q.items()}
        F.update({(0,1,k):4*C1*v for k,v in r.items()})
        return A.clean(F,g)

    def total_column(self,g,n,side,key):
        """d on unnormalised realization truncated to bar degrees 0..2.
        Keys (bar degree, fibre side, DR basis). Cochain degree q-n.
        """
        assert 0<=n<=2
        A=self.chart(g,n);q=len(key[0])+side
        R={(n,s,k):v for (s,k),v in A.fm_column(side,key).items()}
        if n:
            for i in range(n+1):
                B=self.face(g,n,i).apply({key:1})
                R=add(R,{(n-1,side,k):v for k,v in B.items()},(-1)**(q+i))
        return A.clean(R,A.out)


def verify():
    rng=Random(369); counts=dict(d=0,phi=0,face=0,deg=0,precision=0,total=0,tail=0)
    def sample(A,q=None,fil=0):
        while True:
            q0=rng.randrange(min(2,A.n)+1) if q is None else q
            I=tuple(sorted(rng.sample(range(A.n),q0)))
            a=[0]*A.n
            for _ in range(rng.randrange(max(1,A.J-q0))):a[rng.randrange(A.n)]+=1
            if sum(a)+q0>=fil:
                e=tuple(rng.randrange(min(m,3)) for m in A.m)
                return (I,e,tuple(a))
    # Full actual shape with all listed coefficient roots retained. Unit values
    # are diagnostic inputs; M=125,G=25,h=5 and v=1,2,5 satisfy low contact.
    # Smaller orders exercise additional matrix columns without huge enumeration.
    for M,G,h,v,N in [(5,5,1,1,2),(125,25,5,1,3),(125,25,5,2,3),(125,25,5,5,3)]:
        O=Overlap((M,M,M),({(0,0,0):5},{(0,0,0):1},{(0,0,0):1}),0,1,v,N)
        for g in (G,h):
            for n in range(3):
                A=O.chart(g,n)
                for _ in range(4):
                    k=sample(A,fil=2);F={k:1}
                    assert A.d(A.d(F))=={};counts['d']+=1
                    assert A.clean(A.d(A.phi(F,2)),A.out)==A.clean(A.phi(A.d(F),2),A.out);counts['phi']+=1
                    T={}
                    for (nn,s,b),z in O.total_column(g,n,0,k).items():
                        T=add(T,O.total_column(g,nn,s,b),z)
                    assert A.clean(T,A.out)=={};counts['total']+=1
                if n:
                    k=sample(A,fil=2);F={k:1}
                    for i in range(n+1):
                        f=O.face(g,n,i);B=f.B
                        assert B.clean(f.apply(A.d(F)),B.out)==B.clean(B.d(f.apply(F)),B.out)
                        assert B.clean(f.apply(A.phi(F,2)),B.out)==B.clean(B.phi(f.apply(F),2),B.out);counts['face']+=1
                if n>=2:
                    F={sample(A):1}
                    for j in range(1,n+1):
                        for i in range(j):
                            a=O.face(g,n-1,i).apply(O.face(g,n,j).apply(F))
                            b=O.face(g,n-1,j-1).apply(O.face(g,n,i).apply(F));assert a==b;counts['face']+=1
                if n<2:
                    F={sample(A):1}
                    for i in range(n+1):
                        s=O.degeneracy(g,n,i);assert O.face(g,n+1,i).apply(s.apply(F))==F
                        assert O.face(g,n+1,i+1).apply(s.apply(F))==F;counts['deg']+=2
        for n in range(3):
            A=O.chart(G,n);f=O.precision(G,h,n);F={sample(A,fil=2):1};B=f.B
            assert B.clean(f.apply(A.d(F)),B.out)==B.clean(B.d(f.apply(F)),B.out)
            assert B.clean(f.apply(A.phi(F,2)),B.out)==B.clean(B.phi(f.apply(F),2),B.out);counts['precision']+=1
            for i in range(n+1) if n else ():
                left=O.face(h,n,i).apply(f.apply(F));right=O.precision(G,h,n-1).apply(O.face(G,n,i).apply(F));assert left==right;counts['precision']+=1
    for N in range(1,11):
        J=cutoff(N)
        for q in range(5):
            for a in range(max(0,J-q),J+6):
                assert a+q-vp(factorial(a))-2>=N;counts['tail']+=1
    # Small finite chart verifies the log/cup cycle in the full FM fibre.
    # The arithmetic geometry input is a diagnostic radicand fixture.
    O=Overlap((5,5),({(0,0):5},{(0,0):1}),0,1,1,1)
    Q=O.primitive_candidate(5,32);assert Q
    R={}
    for (n,side,k),z in Q.items():R=add(R,O.total_column(5,n,side,k),z)
    assert O.chart(5,0).clean(R,5)=={}
    counts['primitive_candidate_cycle']=1
    print('PASS',counts)

if __name__=='__main__':verify()
