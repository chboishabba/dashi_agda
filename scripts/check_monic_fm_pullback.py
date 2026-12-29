"""Consumer-relative pullback through the original monic FM columns.
Paper 8/11, typed hyperfabric #1597: retain preimages, not all exponent words.
Scope: monomial right-hand sides and the certified diagnostic reduction.
No claim of genuine AP199 normalization or an intrinsic complexity bound.
"""
from functools import lru_cache
from itertools import product
from random import Random
from check_monic_fm_bar import add
from check_monic_fm_carry_packets import carry_packets, valuation
from check_monic_fm_fibres import (Mixed, shapes, grade, nondegenerate, clean, diff,
                                   restrict, lift, chart, rank)


def exponent_fibre(V, rhs, upper, lower):
    """Exact bounded integer pullback A e = rhs, no character division."""
    n=len(V);m=len(rhs)
    def visit(left,bound,got):
        if not left:
            if not any(bound):yield tuple(got[i] for i in range(n))
            return
        ranges={}
        for j in left:
            lo,hi=lower[j],upper[j]
            for i in range(m):
                a=V[j][i]
                mn=sum(V[k][i]*lower[k] for k in left if k!=j)
                mx=sum(V[k][i]*upper[k] for k in left if k!=j)
                if a:
                    lo=max(lo,-(-(bound[i]-mx)//a));hi=min(hi,(bound[i]-mn)//a)
                elif not mn<=bound[i]<=mx:return
            if lo>hi:return
            ranges[j]=(lo,hi)
        j=min(left,key=lambda j:ranges[j][1]-ranges[j][0]);lo,hi=ranges[j]
        for e in range(lo,hi+1):
            yield from visit(tuple(k for k in left if k!=j),tuple(x-e*y for x,y in zip(bound,V[j])),got|{j:e})
    yield from visit(tuple(range(n)),tuple(rhs),{})


def monomial_fibre(B,V,upper,lower,shift,pd,target,coefficient=1,stats=None):
    """Pull a target normal monomial back through triangular monomial carries.
    Enumerates possible carries, then solves bounded exponent fibres. Coefficients
    can cancel: caller checks the ORIGINAL column on every resulting candidate.
    """
    _,out,ap=target
    if not coefficient%B.out:return
    initial_budget=B.N-valuation(coefficient)
    if any(x<y for x,y in zip(ap,pd)):return
    rhs=[]
    for u in B.u:
        if len(u)!=1:raise ValueError('nonmonomial RHS: no certified inverse rule')
        rhs.append(next(iter(u.items())))
    lo=[shift[i]+sum(V[j][i]*lower[j] for j in range(len(V))) for i in range(B.n)]
    hi=[shift[i]+sum(V[j][i]*upper[j] for j in range(len(V))) for i in range(B.n)]
    def walk(i,extra,wanted,budget):
        if i<0:
            yield from exponent_fibre(V,wanted,upper,lower);return
        j=ap[i]-pd[i];m=B.m[i]
        start=max(j,0,-(-(lo[i]+extra[i]-out[i])//m))
        stop=(hi[i]+extra[i]-out[i])//m
        u,uc=rhs[i]
        # Exact p-adic packet pruning before opening the bounded affine fibre.
        # lower is a certified lower bound for the valuation of every member.
        for packet,lower_val in carry_packets(start,stop,j,pd[i],uc,budget,stats=stats):
            for t in packet:
                w=list(wanted);w[i]=out[i]+m*t-extra[i]-shift[i]
                new=[a+(t-j)*b for a,b in zip(extra,u)]
                yield from walk(i-1,new,w,budget-lower_val)
    yield from walk(B.n-1,[0]*B.n,[0]*B.n,initial_budget)


def phase_exponents(k,shift,target,modulus,lo,hi):
    """All bounded solutions k*a+shift=target (mod modulus)."""
    from math import gcd
    if modulus<=0 or k<=0: raise ValueError('positive modulus and scale required')
    d=gcd(k,modulus); b=(target-shift)%modulus
    if b%d:return range(0)
    period=modulus//d
    a=0 if period==1 else (b//d)*pow(k//d,-1,period)%period
    first=a+((lo-a+period-1)//period)*period
    return range(first,hi+1,period)


def isolated_phase_axis(A,B,V,t):
    # Only isolate a genuine independent phase coordinate. No other
    # relation carry or source variable may affect the target phase.
    if not (0<=t<len(V) and t<B.n):return False
    return (V[t][t]>0 and all(not x for i,x in enumerate(V[t]) if i!=t)
            and all(not v[t] for i,v in enumerate(V) if i!=t)
            and B.u[t]=={B.z:1}
            and all(not e[t] for u in B.u for e in u))


def pinned_monomial_fibre(B,V,upper,lower,shift,pd,target,coefficient,stats,t):
    # The already-normalized PD term contributes shift[t]; source exponent
    # parents are exact congruence solutions, not log-basis coefficients.
    for a in phase_exponents(V[t][t],shift[t],target[1][t],B.m[t],lower[t],upper[t]):
        lo=list(lower);hi=list(upper);lo[t]=hi[t]=a
        yield from monomial_fibre(B,V,tuple(hi),tuple(lo),shift,pd,target,coefficient,stats)


class Pullback:
    """Sparse transpose by original exponent/PD fibres; never scans basis e."""
    def __init__(self,O,phase_pin=False,include_phi=True,include_d=True):self.O=O;self.confirmed=0;self.candidates=0;self.carry_stats={};self.phase_pin=phase_pin;self.include_phi=include_phi;self.include_d=include_d
    @lru_cache(maxsize=8192)
    def terms(self,g,n,s,I,a,kind,arg):
        O=self.O;A=O.chart(g,n);k=(I,A.z,a)
        ident=[A.unitvec(j) for j in range(A.n)]
        if kind=='d':
            B=A;F=A.d({k:1});V=ident
        elif kind=='phi':
            B=A;F=A.phi({k:1},O.w);V=[A.unitvec(j,5) for j in range(A.n)]
        elif kind=='face':
            f=O.face(g,n,arg);B=f.B;F=f.apply({k:1});V=f.vars
        elif kind=='rho':
            f=O.precision(g,arg,n);B=f.B;F=f.apply({k:1});V=f.vars
        else:raise ValueError(kind)
        return B,tuple(V),tuple(F.items())
    def term_fibres(self,g,n,s,I,a,kind,arg,target):
        A=self.O.chart(g,n);B,V,F=self.terms(g,n,s,I,a,kind,arg)
        upper=tuple(m-1 for m in A.m);lower=(0,)*A.n
        for (K,e,b),v in F:
            if K==target[0] and v%B.out:
                t=len(self.O.m)
                if self.phase_pin and kind in ('phi','rho') and isolated_phase_axis(A,B,V,t):
                    yield from pinned_monomial_fibre(B,V,upper,lower,e,b,target,v,self.carry_stats,t)
                else:
                    yield from monomial_fibre(B,V,upper,lower,e,b,target,v,self.carry_stats)
        if kind=='d':
            # d(x^e gamma_a(f) dx_I) = x^e d(fixed)+ sum e_j x^(e-e_j) fixed.
            for j in range(A.n):
                if j in I or tuple(sorted((j,)+I))!=target[0]:continue
                low=list(lower);low[j]=1
                shift=tuple(-int(k==j) for k in range(A.n))
                yield from monomial_fibre(B,V,upper,low,shift,a,target,stats=self.carry_stats)
        elif kind=='phi' and I==target[0] and a==target[2]:
            # The -can term of the FM map, independent of Frobenius.
            yield target[1]
    def valid(self,g,n,s,k):
        A=self.O.chart(g,n);I,e,a=k
        return (all(0<=x<m for x,m in zip(e,A.m)) and grade(k)<A.J
                and (s or grade(k)>=self.O.w) and nondegenerate(self.O,n,k))
    @lru_cache(maxsize=8192)
    def drow(self,g,degree,row):
        O=self.O;t,b,target=row;C=set()
        for n,s,I,a in self.shapes(g,degree):
            kinds=[]
            if self.include_d and n==t and s==b and len(I)+1==len(target[0]):kinds.append(('d',0))
            if self.include_phi and n==t and s==0 and b==1 and len(I)==len(target[0]):kinds.append(('phi',0))
            if n==t+1 and s==b and len(I)==len(target[0]):kinds.extend(('face',j) for j in range(n+1))
            for kind,arg in kinds:
                for e in self.term_fibres(g,n,s,I,a,kind,arg,target):
                    k=(I,e,a)
                    if self.valid(g,n,s,k):C.add((n,s,k))
        self.candidates+=len(C);R={}
        for k in C:
            v=diff(O,g,{k:1}).get(row,0)
            if v:R[k]=v
        self.confirmed+=len(R)
        return R
    @lru_cache(maxsize=32)
    def shapes(self,g,d):return tuple(shapes(self.O,g,d))
    @lru_cache(maxsize=8192)
    def rrow(self,G,h,degree,row):
        O=self.O;t,b,target=row;C=set()
        for n,s,I,a in self.shapes(G,degree):
            if n!=t or s!=b or len(I)!=len(target[0]):continue
            for e in self.term_fibres(G,n,s,I,a,'rho',h,target):
                k=(I,e,a)
                if self.valid(G,n,s,k):C.add((n,s,k))
        self.candidates+=len(C);R={}
        for k in C:
            v=restrict(O,G,h,{k:1}).get(row,0)
            if v:R[k]=v
        self.confirmed+=len(R);return R
    def dstar(self,g,d,F):
        R={}
        for k,v in F.items():R=add(R,self.drow(g,d,k),v)
        return clean(self.O,R)
    def rstar(self,G,h,d,F):
        R={}
        for k,v in F.items():R=add(R,self.rrow(G,h,d,k),v)
        return clean(self.O,R)


class MixedPullback:
    def __init__(self,X,phase_pin=False):self.X=X;self.S=Pullback(X.S,phase_pin);self.H=Pullback(X.H,phase_pin);self.T=Pullback(X.T,phase_pin)
    @lru_cache(maxsize=4096)
    def row(self,row):
        X=self.X;side,k=row
        if side==0:return {('x',j):X.c*v for j,v in self.S.drow(X.G,1,k).items()}
        # r lift = r(s - H delta); H* maps tail side0 to negative side1.
        y=self.H.rstar(X.G,X.h,1,{k:1})
        Hstar={(n,1,l):-v for (n,s,l),v in y.items() if s==0 and grade(l)>=X.S.J}
        y=clean(X.S,add(y,self.H.dstar(X.G,1,Hstar),-1),J=X.S.J)
        return ({('x',j):X.c*v for j,v in y.items()} |
                {('u',j):v for j,v in self.T.drow(X.h,0,k).items()})
    def transpose(self,F):
        R={}
        for k,v in F.items():R=add(R,self.row(k),v)
        return {k:v%self.X.M for k,v in R.items() if v%self.X.M}


def all_keys(O,g,d):
    for n,s,I,a in shapes(O,g,d):
        A=O.chart(g,n)
        for e in product(*(range(m) for m in A.m)):
            k=(I,e,a)
            if nondegenerate(O,n,k):yield n,s,k


def check():
    # A small complete diagnostic verifies reverse incidence against every original column.
    O=chart(2,1,J=3);P=Pullback(O);g=2;h=1
    checks=0
    for d in (0,1):
        D={};R={}
        for k in all_keys(O,g,d):
            for row,v in diff(O,g,{k:1}).items():D.setdefault(row,{})[k]=v
            for row,v in restrict(O,g,h,{k:1}).items():R.setdefault(row,{})[k]=v
        for row in all_keys(O,g,d+1):assert P.drow(g,d,row)==D.get(row,{});checks+=1
        for row in all_keys(O,h,d):assert P.rrow(g,h,d,row)==R.get(row,{});checks+=1
    # Mixed pairing with full-cutoff source, including the chain-lift correction.
    X=Mixed(25,5,5);P=MixedPullback(X);rng=Random(369)
    for owner,O,g,d in [('x',X.S,X.G,1),('u',X.T,X.h,0)]:
        for n,s,I,a in list(shapes(O,g,d))[:6]:
            A=O.chart(g,n);e=tuple(rng.randrange(m) for m in A.m);k=(n,s,(I,e,a))
            if not nondegenerate(O,n,k[2]):continue
            column=X.column(owner,k)
            for row,v in list(column.items())[:2]:assert P.row(row).get((owner,k),0)%X.M==v%X.M;checks+=1
    print('PASS',checks,'complete inverse-row and mixed-pairing checks')

if __name__=='__main__':check()
