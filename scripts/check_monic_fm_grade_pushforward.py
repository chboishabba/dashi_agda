"""Grade-wise cancellation of the diagnostic monic FM fibre.

DASHI Paper 8/11 and #1597: retain the original witnesses and transpose.
The finite geometric series eliminates only the nonzero root grades; grade
zero and low filtration survive. No assertion about primitive normalization.
"""
from math import comb, prod
from itertools import combinations, product
from random import Random


def add(a,b,s=1):
    out=a.copy()
    for k,v in b.items():out[k]=out.get(k,0)+s*v
    return {k:v for k,v in out.items() if v}


def pair(a,b,m):return sum(v*b.get(k,0) for k,v in a.items())%m


class Cancel:
    """Exact split contraction of the nonzero-grade filtered pivot block.

    d(j,F) maps degree j to j+1; ds(j,F) is its transpose. A/B are
    matched eliminated source/target coordinates in consecutive degrees.
    The pivot is -I+K, K nilpotent of index depth. No division required.
    """
    def __init__(self,d,ds,ispair,mod,depth):
        self.d=d;self.ds=ds;self.ispair=ispair;self.mod=mod;self.depth=depth
    def clean(self,F):return {k:v%self.mod for k,v in F.items() if v%self.mod}
    def pick(self,F,s):return {k:v for k,v in F.items() if k[1]==s and self.ispair(k)}
    def swap(self,F,s):return {(n,s,k):v for (n,_,k),v in F.items()}
    def q(self,F):return self.clean({k:v for k,v in F.items() if not self.ispair(k)})
    def H(self,j,F):
        a=self.swap(self.pick(F,1),0);out={}
        for _ in range(self.depth):
            out=add(out,a,-1)
            a=self.clean(add(self.swap(self.pick(self.d(j-1,a),1),0),a))
            if not a:break
        if a:raise ArithmeticError('non-nilpotent grade pivot')
        return self.clean(out)
    def Hs(self,j,F):
        a=self.pick(F,0);out={}
        for _ in range(self.depth):
            out=add(out,self.swap(a,1),-1)
            a=self.clean(add(self.pick(self.ds(j,self.swap(a,1)),0),a))
            if not a:break
        if a:raise ArithmeticError('non-nilpotent transpose pivot')
        return self.clean(out)
    def P(self,j,F):return self.clean(add(add(F,self.d(j-1,self.H(j,F)),-1),self.H(j+1,self.d(j,F)),-1))
    def Ps(self,j,F):return self.clean(add(add(F,self.Hs(j-1,self.ds(j-1,F)),-1),self.ds(j,self.Hs(j,F)),-1))
    def include(self,j,F):return self.P(j,self.q(F))
    def project(self,j,F):return self.q(self.P(j,F))
    def istar(self,j,F):return self.q(self.Ps(j,F))
    def pstar(self,j,F):return self.Ps(j,self.q(F))
    def rd(self,j,F):return self.project(j+1,self.d(j,self.include(j,F)))
    def rds(self,j,F):return self.istar(j,self.ds(j,self.pstar(j+1,F)))


def rootgrade(g,key,M,r=0,V=0,v=0):
    """Vector root grading for independent constant monic base roots.
    The bar variable T has grade zero, X_i has grade v*r+V, and each
    differential dx has the grade of x. Base relation grades are zero.
    """
    n,_,(I,e,a)=key;b=len(e)-n-1
    x=sum(e[b+1:])+sum(i>b for i in I)+g*sum(a[b+1:])
    c=[e[j]+int(j in I) for j in range(b)];c[r]+=v*x;c[V]+=x
    return tuple(z%M for z in c)


class GradeMixed:
    """Weld to the existing exact mixed-precision original receiver."""
    def __init__(self,X):
        from check_monic_fm_fibres import diff, grade
        from check_monic_fm_pullback import MixedPullback, Pullback
        self.X=X;self.old=MixedPullback(X);self.M=X.M;self.h=X.h;self.c=X.c
        depth=0;t=X.M
        while t>1 and t%5==0:depth+=1;t//=5
        if t!=1:raise ValueError('only 5-power diagnostic root orders')
        def make(O,g):
            if any(m!=X.M for m in O.m) or any(any(any(e) for e in u) for u in O.u):
                raise ValueError('requires independent constant monic roots')
            P=Pullback(O)
            return Cancel(lambda j,F:diff(O,g,F),lambda j,F:P.dstar(g,j,F),
                          lambda k:grade(k[2])>=O.w and any(rootgrade(g,k,X.M,O.r,O.V,O.v)),
                          5**O.N,depth)
        self.S=make(X.S,X.G);self.T=make(X.T,X.h)
    def column(self,owner,k):
        X=self.X;C=self.S if owner=='x' else self.T;j=1 if owner=='x' else 0
        if C.ispair(k):raise ValueError('eliminated coordinate')
        F={}
        for z,v in C.include(j,{k:1}).items():F=add(F,X.column(owner,z),v)
        a={k:v%self.M//self.c for (s,k),v in F.items() if s==0 and v%self.M}
        b={k:v%self.M for (s,k),v in F.items() if s==1 and v%self.M}
        assert all(v%self.c==0 for (s,k),v in F.items() if s==0)
        return ({(0,k):self.c*v for k,v in self.S.project(2,a).items()} |
                {(1,k):v for k,v in self.T.project(1,b).items()})
    def row(self,row):
        s,k=row;C,j=(self.S,2) if s==0 else (self.T,1)
        if C.ispair(k):raise ValueError('eliminated coordinate')
        F=self.old.transpose({(s,z):v for z,v in C.pstar(j,{k:1}).items()})
        assert all(v%self.c==0 for (o,k),v in F.items() if o=='x')
        a={k:v//self.c for (o,k),v in F.items() if o=='x'}
        b={k:v for (o,k),v in F.items() if o=='u'}
        return ({('x',k):self.c*v for k,v in self.S.istar(1,a).items()} |
                {('u',k):v for k,v in self.T.istar(0,b).items()})
    def rhs(self,mark):return {(1,k):v for k,v in self.T.project(1,{k:self.c*v for k,v in mark.items()}).items()}
    def solve(self,mark,**limits):
        from check_monic_fm_acquire import acquire
        out=acquire(self.column,self.row,self.rhs(mark),self.M,self.h,**limits)
        # Reconstruct original witness or transpose certificate, not just reduced rows.
        if out['status']=='MEMBER':
            a={k:v for (o,k),v in out['witness'].items() if o=='x'}
            b={k:v for (o,k),v in out['witness'].items() if o=='u'}
            a=self.S.include(1,a);b=self.T.include(0,b)
            residual={ (1,k):self.c*v for k,v in mark.items() }
            for o,V in [('x',a),('u',b)]:
                for k,v in V.items():residual=add(residual,self.X.column(o,k),-v)
            # residual is in contracted target complement: correct by H.
            if any(s==0 and v%self.M for (s,k),v in residual.items()):raise ArithmeticError('source reconstruction failed')
            r={k:v%self.M for (s,k),v in residual.items() if s==1 and v%self.M}
            corr=self.T.H(1,r);b=self.T.clean(add(b,corr))
            for k,v in corr.items():residual=add(residual,self.X.column('u',k),-v)
            if any(v%self.M for v in residual.values()):raise ArithmeticError('original replay failed')
            out['original_witness']={('x',k):v for k,v in a.items()} | {('u',k):v for k,v in b.items()}
        elif out['status']=='NONMEMBER':
            F=out['certificate'];a={k:v for (s,k),v in F.items() if s==0};b={k:v for (s,k),v in F.items() if s==1}
            # source dual coefficients are read modulo h; c is in source columns.
            b=self.T.pstar(1,b)
            # A reduced separator annihilates target boundaries, but R need
            # not preserve our chosen splitting. Subtract the transported
            # source-cycle charge H_S^* R^* b before replay on ALL columns.
            pull=self.old.transpose({(1,k):v for k,v in b.items()})
            assert all(v%self.c==0 for (o,k),v in pull.items() if o=='x')
            charge={k:v//self.c for (o,k),v in pull.items() if o=='x'}
            a=self.S.clean(add(self.S.pstar(2,a),self.S.Hs(1,charge),-1))
            cert={(0,k):v for k,v in a.items()} | {(1,k):v for k,v in b.items()}
            if self.old.transpose(cert) or not pair(cert,{(1,k):self.c*v for k,v in mark.items()},self.M):
                raise ArithmeticError('original separator replay failed')
            out['original_certificate']=cert
        return out


def ranks(M,g,J,d,w=2,base_roots=1):
    """Exact normalized ranks; unique base exponents for vector grade zero."""
    total=retained=0
    for n in range(3):
        m=(M,)*base_roots+(g,)*(n+1);l=len(m)
        for side in (0,1):
            q=d+n-side
            if not 0<=q<=l or q>=J:continue
            for I in combinations(range(l),q):
                for a in product(range(J-q),repeat=l):
                    fil=sum(a)+q
                    if fil>=J or (side==0 and fil<w):continue
                    count=prod(x-1 if j>base_roots and j not in I and not a[j] else x for j,x in enumerate(m))
                    total+=count;retained+=count//M**base_roots if fil>=w else count
    return total,retained


def period_chart(M,N,u,eps,v=1,full=False,J=None):
    """AP199 first-bottom pre-W marked-value chart; eps is a sign.
    Retain all other genuinely independent roots in applications; this is
    the r,V,T_M factor, not a full deck-equivariant supported diagram.
    """
    from check_monic_fm_bar import Overlap,cutoff
    if M<=0 or u%5==0 or eps not in (-1,1):raise ValueError('invalid signed unit radicand')
    b=3 if full else 2
    rhs=tuple({(0,)*b:a} for a in ((5,eps*u,u*u) if full else (5,eps*u)))
    O=Overlap((M,)*b,rhs,0,1,v,N)
    if J is not None:
        assert J>=cutoff(N);O.J=J
    return O


def period_retraction(M,N,g,n,u,eps,v=1,J=None):
    """The genuine coefficient-splitting period is redundant at j=1:
    T_M -> V^2, not T_M -> 1. The inverse phase T is unchanged.
    """
    from check_monic_fm_bar import Map,add
    A=period_chart(M,N,u,eps,v,False,J).chart(g,n)
    B=period_chart(M,N,u,eps,v,True,J).chart(g,n)
    i=Map(A,B,[B.unitvec(j) for j in (0,1,*range(3,B.n))],
            [(j,B.one()) for j in (0,1,*range(3,B.n))])
    factor=A.clean(add(A.mon(A.unitvec(1,M)),A.const(eps*u)))
    p=Map(B,A,[A.unitvec(0),A.unitvec(1),A.unitvec(1,2)]+[A.unitvec(j) for j in range(2,A.n)],
            [(0,A.one()),(1,A.one()),(1,factor)]+[(j,A.one()) for j in range(2,A.n)])
    return i,p


def period_mixed(M,G,h,u,eps,v=1):
    from check_monic_fm_fibres import Mixed
    X=Mixed(M,G,h)
    X.S=period_chart(M,X.S.N,u,eps,v)
    X.T=period_chart(M,X.T.N,u,eps,v)
    X.H=period_chart(M,X.H.N,u,eps,v,J=X.T.J)
    return X


def check():
    # Exact independent cone fixtures. Grade 0 is retained; grade 1->5->0
    # over Z/25, with a low-filtration spectator and nonzero cochain d.
    checks=0;rng=Random(369)
    for M in (5,25,125):
        for modulus in (5,25,125):
            depth=0;t=M
            while t>1:depth+=1;t//=5
            # Two-term base complex with scalar differential, same scalar on
            # all grades, and filtered-to-low outputs from Frobenius.
            for _ in range(5):
                u=rng.randrange(modulus);co=[rng.randrange(modulus) for _ in range(M)]
                def k(side,a,f):return (0,side,(a,f))
                def keys(j):
                    return ([k(0,a,1) for a in range(M)] if j in (0,1) else [])+([k(1,a,f) for a in range(M) for f in (0,1)] if j in (1,2) else [])
                def col(j,z):
                    _,side,(a,f)=z;R={}
                    if not side:
                        if j==0:R[k(0,a,1)]=u
                        R=add(R,{k(1,a,1):-1});R=add(R,{k(1,5*a%M,1):co[a],k(1,5*a%M,0):1})
                    elif j==1:R[k(1,a,f)]=-u
                    return {x:v%modulus for x,v in R.items() if v%modulus}
                def d(j,F):
                    R={}
                    for z,v in F.items():R=add(R,col(j,z),v)
                    return {x:v%modulus for x,v in R.items() if v%modulus}
                def ds(j,F):return {z:v for z in keys(j) if (v:=pair(col(j,z),F,modulus))}
                C=Cancel(d,ds,lambda z:z[2][1]==1 and z[2][0]!=0,modulus,depth)
                for j in (0,1,2):
                    K=keys(j);F={z:rng.randrange(modulus) for z in K};F=C.clean(F)
                    G=C.clean({z:rng.randrange(modulus) for z in K})
                    assert not d(j+1,d(j,F));assert C.P(j,C.P(j,F))==C.P(j,F)
                    assert C.P(j+1,d(j,F))==d(j,C.P(j,F))
                    assert C.project(j,C.include(j,C.q(F)))==C.q(F)
                    assert C.include(j,C.project(j,F))==C.P(j,F)
                    assert pair(C.P(j,F),G,modulus)==pair(F,C.Ps(j,G),modulus)
                    assert not C.rd(j+1,C.rd(j,C.q(F)));checks+=7
                    assert pair(C.rd(j,C.q(F)),C.q(d(j,G)),modulus)==pair(C.q(F),C.rds(j,C.q(d(j,G))),modulus);checks+=1
                # A deliberately noncommuting restriction R=I+dJ+Jd.
                # This exercises the source-cycle charge in the dual replay.
                def J(j,F):
                    K=keys(j-1);R={}
                    if K:
                        for z,v in F.items():
                            _,side,(a,f)=z;t=K[(7*a+3*side+f)%len(K)]
                            R[t]=R.get(t,0)+v
                    return C.clean(R)
                def R(j,F):return C.clean(add(add(F,d(j-1,J(j,F))),J(j+1,d(j,F))))
                def Rs(j,F):return {z:v for z in keys(j) if (v:=pair(R(j,{z:1}),F,modulus))}
                x=C.clean({z:rng.randrange(modulus) for z in keys(1)})
                u0=C.clean({z:rng.randrange(modulus) for z in keys(0)})
                a=d(1,x);b=C.clean(add(R(1,x),d(0,u0)))
                y=C.project(1,x);v=C.project(0,C.clean(add(u0,R(0,C.H(1,x)))))
                got=C.project(1,C.clean(add(b,R(1,C.H(2,a)),-1)))
                assert got==C.clean(add(C.project(1,R(1,C.include(1,y))),C.rd(0,v)))
                dual=C.q(C.clean({z:rng.randrange(modulus) for z in keys(1)}))
                bstar=C.pstar(1,dual);astar=C.clean(add({},C.Hs(1,Rs(1,bstar)),-1))
                assert pair(got,dual,modulus)==(pair(b,bstar,modulus)+pair(a,astar,modulus))%modulus
                checks+=2
    print('PASS',checks,'exact contraction, reconstruction, transpose and transport identities')
    for b in (1,2,3):
        for g,J,d in [(25,3,1),(25,3,2),(5,6,1),(5,6,0)]:
            print('base roots',b,'g,J,d',g,J,d,'raw,retained',ranks(125,g,J,d,base_roots=b))
    from sympy import symbols,expand,diff as sd
    x,u=symbols('V u');rc=0
    for M in (5,25,125):
        for eps in (-1,1):
            f=x**M-eps*u;Q=x**M+eps*u
            assert expand(f*Q-(x**(2*M)-u*u))==0;rc+=1
            assert expand(sd(f*Q,x)-2*M*x**(2*M-1))==0;rc+=1
            # Ordinary coefficient Frobenius fixes u; substitution V^2 commutes.
            assert expand((x**5)**(2*M)-u*u-(f*Q).subs(x,x**5))==0;rc+=1
    print('PASS',rc,'signed period relation, derivative and Frobenius polynomial identities')


def check_original():
    """Original-column integration check, deliberately bounded. Run in repo."""
    from check_monic_fm_fibres import Mixed, shapes, nondegenerate
    X=Mixed(5,5,5);G=GradeMixed(X);checks=0
    for owner,C,O,g,d in [('x',G.S,X.S,X.G,1),('u',G.T,X.T,X.h,0)]:
        for n,s,I,a in list(shapes(O,g,d))[:12]:
            A=O.chart(g,n)
            for e in (A.z,tuple(min(1,m-1) for m in A.m)):
                k=(n,s,(I,e,a))
                if C.ispair(k) or not nondegenerate(O,n,k[2]):continue
                col=G.column(owner,k)
                for row,v in list(col.items())[:2]:
                    assert G.row(row).get((owner,k),0)%X.M==v%X.M;checks+=1
    # Full diagnostic remains bounded and uses the unnormalized candidate.
    print('PASS',checks,'original-column grade pairing checks')
    pc=0
    for u,eps in [(2,1),(7,-1)]:
        i,p=period_retraction(5,1,5,0,u,eps)
        A=i.A;B=i.B
        for I,a in [((),(0,2,0)),((1,),(0,1,0))]:
            F={(I,A.z,a):1}
            assert p.apply(i.apply(F))==F;pc+=1
            assert B.clean(i.apply(A.d(F)),B.out)==B.clean(B.d(i.apply(F)),B.out);pc+=1
            assert B.clean(i.apply(A.phi(F,2)),B.out)==B.clean(B.phi(i.apply(F),2),B.out);pc+=1
        F={((),B.z,(0,0,2,0)):1}
        assert A.clean(p.apply(B.phi(F,2)),A.out)==A.clean(A.phi(p.apply(F),2),A.out);pc+=1
        assert A.clean(p.apply(B.d(F)),A.out)==A.clean(A.d(p.apply(F)),A.out);pc+=1
    print('PASS',pc,'original period retraction controls')

if __name__=='__main__':
    import sys
    check_original() if '--original' in sys.argv else check()
