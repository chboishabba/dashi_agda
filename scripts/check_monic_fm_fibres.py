"""Exact diagnostic marked retraction, normalized bar and mixed precision.
Existing FM producer is the owner; no replacement of the syntomic comparison.
Brox CP087-O/RA224, AMMN 2003.12541; DASHI Paper 8/11 and typed tower #1597.
"""
from functools import lru_cache
from itertools import product, combinations
from math import comb, prod
from random import Random
from check_monic_fm_bar import PD, Map, Overlap, add, scale, cutoff


def chart(M,N,full=False,J=None):
    # Only the disclosed diagnostic radicands equal 1, contact v=1.
    O=(Overlap((M,M,M),({(0,0,0):5},{(0,0,0):1},{(0,0,0):1}),0,1,1,N)
       if full else Overlap((M,),({(0,):5},),0,0,0,N))
    if J is not None:
        assert J>=cutoff(N);O.J=J
    return O


class SumMap(Map):
    """Monomial substitution; source relation can map to a SUM of PD relations."""
    def __init__(self,A,B,variables,relations):
        super().__init__(A,B,variables,[None]*A.n)
        self.terms=relations
    @lru_cache(maxsize=4096)
    def gamma_image(self,i,n):
        B=self.B
        C=[B.one()]+[{} for _ in range(n)]
        for j,f in self.terms[i]:
            D=[B.mul(B.pow(f,k),B.gamma(j,k)) for k in range(n+1)]
            C=[B.clean(sum_pd(B,(B.mul(C[k],D[r-k]) for k in range(r+1))))
               for r in range(n+1)]
        return C[n]
    def apply(self,F):
        B=self.B;R={}
        for (I,e,a),v in F.items():
            forms=super().apply({(I,e,self.A.z):v})
            C=B.one()
            for j,t in enumerate(a):
                if t:C=B.mul(C,self.gamma_image(j,t))
            for (K,f,b),w in forms.items():
                R=add(R,B.form(B.mul({(f,b):w},C),K))
        return B.clean(R)


def sum_pd(B,terms):
    R={}
    for T in terms:R=add(R,T)
    return B.clean(R)


def retraction(M,N,g,n,J=None):
    A=chart(M,N,False,J).chart(g,n); B=chart(M,N,True,J).chart(g,n)
    # f_z -> V^M f_r + 5 f_V; each overlap relation maps exactly.
    i=SumMap(A,B,[(1,1,0)+(0,)*(n+1)]+[B.unitvec(j) for j in range(3,B.n)],
             [[(0,B.mon(B.unitvec(1,M))),(1,B.const(5))]]+ [[(j,B.one())] for j in range(3,B.n)])
    p=SumMap(B,A,[A.unitvec(0),A.z,A.z]+[A.unitvec(j) for j in range(1,A.n)],
             [[(0,A.one())],[],[]]+[[(j,A.one())] for j in range(1,A.n)])
    return i,p


def grade(key):return len(key[0])+sum(key[2])


def nondegenerate(O,n,key):
    I,e,a=key
    return all(e[j] or a[j] or j in I for j in range(len(O.m)+1,len(O.m)+1+n))


def clean(O,F,J=None,normalized=True):
    mod=5**O.N
    return {k:v%mod for k,v in F.items() if v%mod and (J is None or grade(k[2])<J)
            and (not normalized or nondegenerate(O,k[0],k[2]))}


def diff(O,g,F,normalized=True):
    R={}
    for (n,s,k),v in F.items():R=add(R,O.total_column(g,n,s,k),v)
    return clean(O,R,normalized=normalized)


def restrict(O,G,h,F):
    R={}
    for (n,s,k),v in F.items():
        R=add(R,{(n,s,l):a for l,a in O.precision(G,h,n).apply({k:v}).items()})
    return clean(O,R)


def tail_H(O,F,J):
    # Fibre of -can: dH+Hd=id, with simplicial signs cancelling horizontally.
    assert all(grade(k)>=J for n,s,k in F)
    return clean(O,{(n,0,k):-v for (n,s,k),v in F.items() if s==1})


def lift(S,H,g,F):
    assert S.N==H.N and S.J<=H.J
    F=clean(S,F,J=S.J)
    delta=clean(H,add(diff(H,g,F),diff(S,g,F),-1))
    assert all(grade(k)>=S.J for n,s,k in delta)
    return clean(H,add(F,tail_H(H,delta,S.J),-1))


def shapes(O,g,d):
    for n in range(3):
        A=O.chart(g,n)
        for side in (0,1):
            q=d+n-side
            if not 0<=q<=A.n or q>=A.J:continue
            for I in combinations(range(A.n),q):
                def multi(k,left,prefix):
                    if k==A.n:
                        if sum(prefix)+q >= (O.w if side==0 else 0):yield prefix
                        return
                    for a in range(left+1):yield from multi(k+1,left-a,prefix+(a,))
                for a in multi(0,A.J-1-q,()):yield n,side,I,a


def rank(O,g,d,normalized=True):
    count=0
    for n,s,I,a in shapes(O,g,d):
        A=O.chart(g,n); b=len(O.m)+1
        count+=prod(m-1 if normalized and b<=j and j not in I and not a[j] else m
                    for j,m in enumerate(A.m))
    return count


class Mixed:
    """Original source at h, target at M, with exact lifted precision map."""
    def __init__(self,M,G,h,full=False):
        N=0;t=M
        while t%5==0 and t>1:N+=1;t//=5
        L=0;t=h
        while t%5==0 and t>1:L+=1;t//=5
        assert t==1 and 5**N==M and 0<L<=N and G%h==0
        self.M=M;self.h=h;self.c=M//h;self.G=G
        self.S=chart(M,L,full);self.T=chart(M,N,full);self.H=chart(M,L,full,self.T.J)
    def column(self,owner,key):
        if owner=='x':
            a=diff(self.S,self.G,{key:1})
            b=restrict(self.H,self.G,self.h,lift(self.S,self.H,self.G,{key:1}))
            return {(0,k):self.c*v for k,v in a.items()} | {(1,k):self.c*v for k,v in b.items()}
        assert owner=='u'
        return {(1,k):v for k,v in diff(self.T,self.h,{key:1}).items()}
    def dimensions(self):return (rank(self.S,self.G,2),rank(self.S,self.G,1),rank(self.T,self.h,1),rank(self.T,self.h,0))


def check():
    rng=Random(369);checks=0
    for M,G,h,N in [(5,5,1,1),(125,25,5,1),(125,25,5,3)]:
        S=chart(M,N);B=chart(M,N,True)
        for g in (G,h):
            for n in range(3):
                i,p=retraction(M,N,g,n)
                A=i.A;C=i.B
                for _ in range(1):
                    q=rng.randrange(min(A.n,A.J-1)+1)
                    I=tuple(range(q));e=tuple(rng.randrange(min(m,3)) for m in A.m)
                    a=[0]*A.n
                    for j in range(max(0,2-q)):a[rng.randrange(A.n)]+=1
                    F={(I,e,tuple(a)):1}
                    assert p.apply(i.apply(F))==F
                    assert C.clean(i.apply(A.d(F)),C.out)==C.clean(C.d(i.apply(F)),C.out)
                    assert C.clean(i.apply(A.phi(F,2)),C.out)==C.clean(C.phi(i.apply(F),2),C.out)
                    checks+=3
                    # Project a full-chart column (not merely an included column).
                    full={((0,),tuple(rng.randrange(min(m,3)) for m in C.m),(0,1)+(0,)*(C.n-2)):1}
                    assert A.clean(p.apply(C.d(full)),A.out)==A.clean(A.d(p.apply(full)),A.out)
                    assert A.clean(p.apply(C.phi(full,2)),A.out)==A.clean(A.phi(p.apply(full),2),A.out)
                    checks+=2
                    if n:
                        ii,pp=retraction(M,N,g,n-1)
                        for j in range(n+1):
                            assert B.face(g,n,j).apply(i.apply(F))==ii.apply(S.face(g,n,j).apply(F));checks+=1
                            assert S.face(g,n,j).apply(p.apply(full))==pp.apply(B.face(g,n,j).apply(full));checks+=1
                if g==G:
                    ii,pp=retraction(M,N,h,n)
                    assert B.precision(G,h,n).apply(i.apply(F))==ii.apply(S.precision(G,h,n).apply(F));checks+=1
                    assert S.precision(G,h,n).apply(p.apply(full))==pp.apply(B.precision(G,h,n).apply(full));checks+=1
                if n<2:
                    ii,pp=retraction(M,N,g,n+1)
                    for j in range(n+1):
                        assert B.degeneracy(g,n,j).apply(i.apply(F))==ii.apply(S.degeneracy(g,n,j).apply(F));checks+=1
                        assert S.degeneracy(g,n,j).apply(p.apply(full))==pp.apply(B.degeneracy(g,n,j).apply(full));checks+=1
        if h>=5 and N==1:
            # Mark has the coefficient h here. Larger-N tests cannot divide a reduced candidate.
            a=S.primitive_candidate(h,32);b=B.primitive_candidate(h,32);i,p=retraction(M,N,h,0)
            for s in (0,1):
                aa={k:v for (n,t,k),v in a.items() if t==s};bb={k:v for (n,t,k),v in b.items() if t==s}
                assert i.B.clean(i.apply(aa),h)==bb
                assert p.A.clean(p.apply(bb),h)==aa;checks+=2
    O=Mixed(125,25,5)
    for n,s,I,a in list(shapes(O.S,O.G,1))[:16]:
        A=O.S.chart(O.G,n);e=tuple(rng.randrange(min(m,3)) for m in A.m);k=(I,e,a)
        F={(n,s,k):1}
        L=lift(O.S,O.H,O.G,F)
        assert clean(O.S,L,J=O.S.J)==clean(O.S,F)
        assert diff(O.H,O.G,L)==lift(O.S,O.H,O.G,diff(O.S,O.G,F));checks+=2
    for n in (1,2):
        A=O.S.chart(O.G,n-1)
        F={((0,),A.z,(1,)+(0,)*(A.n-1)):1}
        for j in range(n):
            deg=O.S.degeneracy(O.G,n-1,j).apply(F)
            D={(n,0,k):v for k,v in deg.items()}
            assert not clean(O.S,D) and not diff(O.S,O.G,D);checks+=2
    print('PASS',checks,'root retraction, chain, bar, precision, mark and mixed lift controls')
    print('ranks',O.dimensions(),'unnormalized source',rank(O.S,O.G,1,False))

if __name__=='__main__':check()
