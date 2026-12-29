"""Centered original bar: signed permutation parity and exact midpoint coordinates.
Uses the existing monic PD and logarithmic phase producers, not a periodic replacement.
"""
from functools import lru_cache
from math import comb,prod
from random import Random
from check_monic_fm_bar import add,scale
from check_monic_fm_fibres import clean,diff,restrict,nondegenerate,shapes,lift,tail_H
from check_monic_fm_log_phase import stir,logbasis,balanced_carry,phase_materialize

class Midpoint:
    def __init__(self,O,g):
        self.O=O;self.g=g;self.t=len(O.m)
        if g%2!=1:raise ValueError('odd root order required')
        if any(any(any(e) for e in u) for u in O.u):raise ValueError('independent constant monic base required')
    @lru_cache(maxsize=256)
    def exp(self,n,r):
        A=self.O.chart(self.g,n);R={}
        for j in range(A.J):R=add(R,logbasis(A,self.t,j),pow(r,j,A.mod))
        return A.clean(R)
    def tpow(self,n,k):
        A=self.O.chart(self.g,n);a=k%self.g;q=(k-a)//self.g
        return A.mul(A.mon(A.unitvec(self.t,a)),self.exp(n,q))
    @lru_cache(maxsize=4096)
    def spow(self,n,k):
        A=self.O.chart(self.g,n);half=pow(2,-1,A.mod)
        return A.mul(self.tpow(n,k*((self.g+1)//2)),self.exp(n,-k*half))
    @lru_cache(maxsize=4096)
    def rel(self,n,i,j,sgn):
        A=self.O.chart(self.g,n)
        if i<=self.t:return A.gamma(i,j)
        h=sgn*pow(2,-1,A.mod);R={}
        for k in range(j+1):
            B={}
            for z in range(k,A.J):B=add(B,logbasis(A,self.t,z),stir(z,k,False)*pow(h,z,A.mod))
            B=A.mul(B,A.mon(tuple(self.g*k*x for x in self.O.Z(A))))
            B=A.mul(B,A.mul(A.gamma(i,j-k),self.exp(n,h*(j-k))))
            R=add(R,B)
        return A.clean(R)
    @lru_cache(maxsize=8192)
    def subcol(self,n,key,sgn):
        A=self.O.chart(self.g,n);I,e,a=key
        C=A.mul(A.mon(e),self.spow(n,sgn*sum(e[self.t+1:])))
        for i,j in enumerate(a):
            if j:C=A.mul(C,self.rel(n,i,j,sgn))
        forms={():C};half=pow(2,-1,A.mod)
        for i in I:
            opts=[(i,A.one())] if i<=self.t else [(i,self.spow(n,sgn)),(self.t,A.mul(A.mul(self.spow(n,sgn),A.var(i)),scale(self.tpow(n,-1),sgn*half)))]
            new={}
            for K,V in forms.items():
                for j,W in opts:
                    if j in K:continue
                    L=tuple(sorted(K+(j,)));new[L]=A.clean(add(new.get(L,{}),A.mul(V,W),(-1)**sum(k>j for k in K)))
            forms=new
        R={}
        for K,V in forms.items():R=add(R,A.form(V,K))
        return A.clean(R,A.out)
    def sub(self,F,sgn):
        R={}
        for (n,s,k),v in F.items():R=add(R,{(n,s,l):w for l,w in self.subcol(n,k,sgn).items()},v)
        return clean(self.O,R)
    def tolog(self,F):
        R={};t=self.t
        for (n,s,(I,e,a)),v in F.items():
            A=self.O.chart(self.g,n);eps=int(t in I);b,q=balanced_carry(e[t]+eps,self.g)
            for k in range(a[t],A.J):
                c=stir(k,a[t],False)
                if not c:continue
                for z in range(k,A.J-len(I)-sum(a)+a[t]):
                    ee=list(e);ee[t]=b;aa=list(a);aa[t]=z
                    l=(n,s,(I,tuple(ee),tuple(aa)))
                    R[l]=R.get(l,0)+v*c*comb(z,k)*q**(z-k)
        return clean(self.O,R)
    def fromlog(self,F):
        R={};t=self.t
        for (n,s,(I,e,a)),v in F.items():
            A=self.O.chart(self.g,n);eps=int(t in I)
            ee=list(e);ee[t]=0;aa=list(a);aa[t]=0
            C=A.mul(A.mon(ee),{(A.z,tuple(aa)):1})
            for (_,p,b),c in phase_materialize(A,t,{(e[t],a[t],eps):1}).items():
                R=add(R,{(n,s,l):w for l,w in A.form(A.mul(C,{(p,b):c}),I).items()},v)
        return clean(self.O,R)
    def encode(self,F):return self.tolog(self.sub(F,1))
    def decode(self,F):return self.sub(self.fromlog(F),-1)
    def mirror_key(self,k):
        n,s,(I,e,a)=k;t=self.t
        J=tuple(i if i<=t else 2*t+n+1-i for i in I)
        sign=(-1)**(n*(n+1)//2+a[t]+int(t in I)+sum(x>y for j,x in enumerate(J) for y in J[j+1:]))
        return (n,s,(tuple(sorted(J)),e[:t]+(-e[t],)+e[t+1:][::-1],a[:t+1]+a[t+1:][::-1])),sign
    def mirror(self,F):return clean(self.O,{self.mirror_key(k)[0]:v*self.mirror_key(k)[1] for k,v in F.items()})
    def odd(self,F):return clean(self.O,scale(add(F,self.mirror(F),-1),pow(2,-1,5**self.O.N)))
    def parity_pack(self,F):
        assert self.odd(F)==F
        return {k:v for k,v in F.items() if k<=self.mirror_key(k)[0]}
    def parity_unpack(self,F):
        R={}
        for k,v in F.items():
            l,s=self.mirror_key(k)
            if k>l or (k==l and s==1):raise ValueError('not an odd orbit representative')
            R[k]=v
            if l!=k:R[l]=-s*v
        return clean(self.O,R)
    def reverse(self,F):return self.decode(self.mirror(self.encode(F)))

    @lru_cache(maxsize=4096)
    def subrow(self,row,sgn):
        n,s,(K,out,b)=row;A=self.O.chart(self.g,n);t=self.t;g=self.g
        D=len(K)+s-n;found=set()
        for nn,ss,I,a in shapes(self.O,g,D):
            if (nn,ss)!=(n,s) or len(I)!=len(K) or sum(a)>sum(b):continue
            options=[None] if I==K else []
            if t not in I:
                options += [i for i in I if i>t and tuple(sorted((set(I)-{i})|{t}))==K]
            for i in options:
                e=list(out)
                if i is not None:e[i]=(e[i]-1)%g
                e[t]=(out[t]-sgn*((g+1)//2)*(sum(e[t+1:])+sum(j>t for j in I))+int(i is not None))%g
                # Transfer of each overlap PD degree contributes Z^g. The
                # converted differential may introduce one further monic carry.
                cap=sum(a[t+1:])+int(i is not None and out[i]==0)
                for k in range(cap+1):
                    for j in range(t):e[j]=(out[j]-g*k*self.O.Z(A)[j])%A.m[j]
                    key=(I,tuple(e),a)
                    if nondegenerate(self.O,n,key):found.add(key)
        return {(n,s,k):v for k in found if (v:=self.subcol(n,k,sgn).get((K,out,b),0))}
    def star(self,F,rowfn):
        R={}
        for k,v in F.items():R=add(R,rowfn(k),v)
        return clean(self.O,R)
    def logrow(self,row,inverse=False):
        n,s,(I,e,a)=row;t=self.t;A=self.O.chart(self.g,n);eps=int(t in I);r=a[t]
        if inverse:b,q=balanced_carry(e[t]+eps,self.g);q=-q;ex=b
        else:ex=(e[t]-eps)%self.g;q=(ex+eps-e[t])//self.g
        R={}
        for j in range(r+1):
            c=(sum(stir(r,k,True)*comb(k,j)*q**(k-j) for k in range(j,r+1)) if inverse
               else sum(stir(k,j,False)*comb(r,k)*q**(r-k) for k in range(j,r+1)))
            aa=list(a);aa[t]=j;ee=list(e);ee[t]=ex;k=(I,tuple(ee),tuple(aa))
            if s or sum(aa)+len(I)>=self.O.w:R[n,s,k]=c
        return clean(self.O,R)
    def encode_star(self,F):return self.star(self.star(F,self.logrow),lambda k:self.subrow(k,1))
    def decode_star(self,F):return self.star(self.star(F,lambda k:self.subrow(k,-1)),lambda k:self.logrow(k,True))
    def reverse_star(self,F):return self.encode_star(self.mirror(self.decode_star(F)))


def odd_ranks(O,g,M,d):
    """Exact retained rank and trace of signed reversal on the centered chart."""
    t=len(O.m);rank=trace=0
    for n,s,I,a in shapes(O,g,d):
        A=O.chart(g,n);fil=sum(a)+len(I)
        if a[t]+int(t in I)>=3:continue
        B=1 if fil>=O.w else prod(O.m)
        counts=[g-int(i not in I and a[i]==0) for i in range(t+1,A.n)]
        rank+=B*g*prod(counts)
        J=tuple(i if i<=t else 2*t+n+1-i for i in I)
        if tuple(sorted(J))!=I or a[t+1:]!=a[t+1:][::-1]:continue
        fixed=B*prod(counts[:(n+1)//2])
        trace+=fixed*(-1)**(n*(n+1)//2+a[t]+int(t in I)+sum(x>y for j,x in enumerate(J) for y in J[j+1:]))
    assert (rank-trace)%2==0
    return rank,trace,(rank-trace)//2


def equivariant_lift(X,F,C=None,D=None):
    """Average the actual mixed lift, retaining its tail defect.
    Returns new lift and degree-minus-one correction to the old lift on cycles.
    The correction is evaluated before precision restriction, at source modulus.
    """
    S,H,g=X.S,X.H,X.G;C=C or Midpoint(S,g);D=D or Midpoint(H,g)
    old=lift(S,H,g,F);mirror=D.reverse(lift(S,H,g,C.reverse(F)))
    delta=clean(H,scale(add(mirror,old,-1),pow(2,-1,5**S.N)))
    correction=tail_H(H,delta,S.J)
    return clean(H,add(old,delta)),correction


def extra_check():
    from check_monic_fm_fibres import Mixed
    from check_monic_fm_grade_pushforward import pair
    X=Mixed(5,5,5);O=X.T;C=Midpoint(O,5);count=0
    for n in (0,1):
        A=O.chart(5,n)
        for s in (0,1):
            for k in list(A.basis(1,2 if s==0 else 0))[:5]:
                if not nondegenerate(O,n,k):continue
                F={(n,s,k):1}
                for f,fs in ((C.encode,C.encode_star),(C.decode,C.decode_star)):
                    if f==C.decode:F0=C.encode(F)
                    else:F0=F
                    for row,v in list(f(F0).items())[:3]:
                        assert pair(F0,fs({row:1}),5)==v%5;count+=1
    print('PASS',count,'original midpoint transpose pairings',flush=True)
    X=Mixed(125,25,5);print('centered retained source (rank,trace,odd)',odd_ranks(X.S,25,125,1));print('centered retained target (rank,trace,odd)',odd_ranks(X.T,5,125,1),flush=True)
    # Mixed cutoff lift is made equivariant, and its exact difference is a
    # nullhomotopy; check on an actual produced cycle at a smaller root chart.
    X=Mixed(25,5,5);S,H=X.S,X.H;A=S.chart(5,0);C=Midpoint(S,5);D=Midpoint(H,5)
    count=0
    for k in list(A.basis(0,2))[:3]:
        F=diff(S,5,{(0,0,k):1})
        if not F:continue
        assert not diff(S,5,F)
        L,K=equivariant_lift(X,F);old=lift(S,H,5,F)
        assert D.reverse(L)==equivariant_lift(X,C.reverse(F))[0]
        assert clean(H,add(L,old,-1))==diff(H,5,K);count+=2
    print('PASS',count,'mixed lift cycle-defect checks',flush=True)


def check():
    from check_monic_fm_fibres import Mixed
    from check_monic_fm_grade_pushforward import period_chart
    rng=Random(369);counts=dict(chart=0,parity=0,chain=0,precision=0,mark=0)
    for O,g,h in ((Mixed(5,5,5).T,5,5),(Mixed(25,5,5).T,5,5),(period_chart(125,3,7,-1),25,5)):
        C=Midpoint(O,g);D=Midpoint(O,h)
        for n in range(3):
            A=O.chart(g,n)
            for k in range(3):
                I=tuple(sorted(rng.sample(range(A.n),k%min(A.n,3))))
                a=[0]*A.n;a[(len(O.m)+k)%A.n]=max(0,2-len(I))
                e=tuple(rng.randrange(m) for m in A.m);key=(I,e,tuple(a));F={(n,0,key):1}
                if not nondegenerate(O,n,key):continue
                assert C.decode(C.encode(F))==F;counts['chart']+=1
                assert C.reverse(C.reverse(F))==F;counts['parity']+=1
                Q=C.odd(C.encode(F));assert C.parity_unpack(C.parity_pack(Q))==Q;counts['parity']+=1
                assert C.reverse(diff(O,g,F))==diff(O,g,C.reverse(F));counts['chain']+=1
                assert D.reverse(restrict(O,g,h,F))==restrict(O,g,h,C.reverse(F));counts['precision']+=1
        print('chart',O.m,O.N,g,h,counts,flush=True)
    X=Mixed(5,5,5);O=X.H;C=Midpoint(O,5);mark=O.primitive_candidate(5,32)
    assert mark and C.reverse(mark)==clean(O,scale(mark,-1));counts['mark']+=1
    print('PASS',sum(counts.values()),counts,flush=True)


class OddCancel:
    """Same finite pivot cancellation in a centered signed-orbit basis."""
    def __init__(self,O,g,M,tensor_phase=False):
        from check_monic_fm_grade_pushforward import Cancel,rootgrade
        from check_monic_fm_log_phase import phase_order
        from check_monic_fm_pullback import Pullback
        from check_monic_fm_fibres import grade
        self.C=Midpoint(O,g);C=self.C;self.mod=5**O.N
        P=Pullback(O,phase_pin=tensor_phase,include_phi=not tensor_phase,include_d=not tensor_phase);n=0;t=M
        while t>1 and t%5==0:n+=1;t//=5
        assert t==1 and all(m==M for m in O.m) and O.J<=6
        paired=lambda k:phase_order(O,k)>=3 or (grade(k[2])>=O.w and any(rootgrade(g,k,M,O.r,O.V,O.v)))
        if tensor_phase:
            from check_monic_fm_phase_tensor import PhaseTensor
            T=PhaseTensor(O);self.tensor=T
            self.other_ds=lambda j,F:T.other_star(g,j,F)
            self.can_term=lambda row:(row[0],0,row[2]) if row[1]==1 and grade(row[2])>=O.w else None
            ds=lambda j,F:clean(O,add(self.other_ds(j,F),T.star(g,g,j,F,'phi')))
        else:ds=lambda j,F:C.decode_star(P.dstar(g,j,C.encode_star(F)))
        self.B=Cancel(lambda j,F:C.encode(diff(O,g,C.decode(F))),ds,paired,self.mod,n+O.N)
    def clean(self,F):return self.B.clean(F)
    def ispair(self,k):return self.B.ispair(k)
    def valid_packet_key(self,k):
        return nondegenerate(self.C.O,k[0],k[2])
    def include(self,j,F):return self.C.decode(self.B.include(j,self.C.parity_unpack(F)))
    def project(self,j,F):return self.C.parity_pack(self.C.odd(self.B.project(j,self.C.encode(F))))
    def pstar(self,j,F):return self.C.encode_star(self.B.pstar(j,self.C.odd(F)))
    def istar(self,j,F):
        C=self.C;R={}
        for k,v in self.B.istar(j,C.decode_star(F)).items():
            l,s=C.mirror_key(k)
            if k==l and s==1:continue
            z=min(k,l);R[z]=R.get(z,0)+v*(1 if k==z else -s)
        return self.clean(R)
    def H(self,j,F):return self.C.decode(self.B.H(j,self.C.encode(F)))
    def Hs(self,j,F):return self.C.encode_star(self.B.Hs(j,self.C.decode_star(F)))


class EquivariantMixed:
    """Actual mixed lift averaged with reversal; the old-lift defect is retained."""
    def __init__(self,X):
        self.X=X;self.__dict__.update({k:getattr(X,k) for k in ('S','T','H','M','G','h','c')})
        self.SC=Midpoint(self.S,self.G);self.TC=Midpoint(self.T,self.h);self.HC=Midpoint(self.H,self.G)
    def column(self,owner,key):
        if owner=='u':return self.X.column(owner,key)
        F={key:1};a=diff(self.S,self.G,F);L,_=equivariant_lift(self.X,F,self.SC,self.HC)
        b=restrict(self.H,self.G,self.h,L)
        return {(0,k):self.c*v for k,v in a.items()}|{(1,k):self.c*v for k,v in b.items()}
    def J(self,F):
        _,K=equivariant_lift(self.X,F,self.SC,self.HC)
        return restrict(self.H,self.G,self.h,K)


class EqPullback:
    def __init__(self,E,tensor_phase=False,batch_mixed=False):
        from check_monic_fm_pullback import MixedPullback
        self.E=E;self.P=MixedPullback(E.X,phase_pin=tensor_phase)
        self.batch_mixed=batch_mixed;self.batch_stats={}
        if tensor_phase:
            from check_monic_fm_phase_tensor import CenteredRhoPullback
            self.P.H=CenteredRhoPullback(E.X.H)
    def transpose(self,F):
        if self.batch_mixed:
            from check_monic_fm_mixed_batch import transpose
            return transpose(self.E,self.P,F,self.batch_stats)
        E=self.E;X=E.X
        a={k:v for (s,k),v in F.items() if s==0};b={k:v for (s,k),v in F.items() if s==1}
        raw=self.P.transpose({(1,k):v for k,v in b.items()})
        mirror=self.P.transpose({(1,k):v for k,v in E.TC.reverse_star(b).items()})
        r={k:v//X.c for (o,k),v in raw.items() if o=='x'}
        r2={k:v//X.c for (o,k),v in mirror.items() if o=='x'}
        z=clean(E.S,scale(add(r,E.SC.reverse_star(r2)),pow(2,-1,X.h)))
        R={( 'x',k):X.c*v for k,v in z.items()}|{(o,k):v for (o,k),v in raw.items() if o=='u'}
        R=add(R,self.P.transpose({(0,k):v for k,v in a.items()}))
        return {k:v%X.M for k,v in R.items() if v%X.M}
    def Jstar(self,F):
        from check_monic_fm_fibres import grade
        E=self.E;X=E.X;D=E.HC
        # J = rho H_tail (tau_H lift tau_S - lift)/2, source degree two (the source-cycle charge).
        y=self.P.H.rstar(X.G,X.h,1,clean(X.H,F))
        y={(n,1,k):-v for (n,s,k),v in y.items() if s==0 and grade(k)>=X.S.J}
        def lstar(y):
            z={(n,1,k):-v for (n,s,k),v in y.items() if s==0 and grade(k)>=X.S.J}
            return clean(X.S,add(y,self.P.H.dstar(X.G,2,z),-1),J=X.S.J)
        return clean(X.S,scale(add(E.SC.reverse_star(lstar(D.reverse_star(y))),lstar(y),-1),pow(2,-1,X.h)))


def odd_receiver(X,tensor_phase=False,packet_persistent=False,direct_packet=False,adaptive_packet=False,batch_mixed=False):
    if adaptive_packet:tensor_phase=packet_persistent=direct_packet=batch_mixed=True
    if batch_mixed:tensor_phase=True
    if direct_packet and not (tensor_phase and packet_persistent):raise ValueError('direct packet needs tensor and packet modes')
    from check_monic_fm_grade_pushforward import GradeMixed,pair
    E=EquivariantMixed(X)
    class Receiver(GradeMixed):
        def __init__(self):
            super().__init__(E);self.old=EqPullback(E,tensor_phase,batch_mixed)
            self.S=OddCancel(E.S,E.G,E.M,tensor_phase);self.T=OddCancel(E.T,E.h,E.M,tensor_phase)
        def packet_row(self,row,P):
            from check_monic_fm_direct_packet import terminal_istar
            s,k=row;C,j=(self.S,2) if s==0 else (self.T,1)
            if C.ispair(k):raise ValueError('eliminated coordinate')
            F=self.old.transpose({(s,z):v for z,v in C.pstar(j,{k:1}).items()})
            assert all(v%self.c==0 for (o,k),v in F.items() if o=='x')
            a={k:v//self.c for (o,k),v in F.items() if o=='x'}
            b={k:v for (o,k),v in F.items() if o=='u'}
            return terminal_istar(self.S,1,a,P,'x',self.c)|terminal_istar(self.T,0,b,P,'u',1)
        def solve(self,mark,**limits):
            rhs=clean(E.T,scale(mark,E.c))
            if E.TC.reverse(rhs)!=clean(E.T,scale(rhs,-1)):raise ValueError('included mark is not odd')
            if packet_persistent:
                from check_monic_fm_packet_persistent import PacketCoordinates
                if adaptive_packet:
                    from check_monic_fm_adaptive import AdaptiveCoordinates
                    limits['coordinate_map']=AdaptiveCoordinates(E.M,{'x':(self.S,E.G),'u':(self.T,E.h)})
                else:limits['coordinate_map']=PacketCoordinates(E.M,{'x':(self.S,E.G),'u':(self.T,E.h)})
            if direct_packet:limits['direct_packet_row']=self.packet_row
            out=super().solve(mark,**limits)
            if out['status']=='MEMBER':
                W=out['original_witness'];a={k:v for (o,k),v in W.items() if o=='x'}
                # R_eq = R + d J + J d; transfer the boundary back to R.
                W=add(W,{('u',k):E.c*v for k,v in E.J(a).items()});W={k:v%E.M for k,v in W.items() if v%E.M}
                res={(1,k):E.c*v for k,v in mark.items()}
                for (o,k),v in W.items():res=add(res,X.column(o,k),-v)
                if any(v%E.M for v in res.values()):raise ArithmeticError('old mixed witness replay failed')
                out['original_witness']=W
            elif out['status']=='NONMEMBER':
                cert=out['original_certificate'];b={k:v for (s,k),v in cert.items() if s==1}
                cert=add(cert,{(0,k):v for k,v in self.old.Jstar(b).items()})
                from check_monic_fm_pullback import MixedPullback
                replay=MixedPullback(X) if tensor_phase else self.old.P
                if replay.transpose(cert) or not pair(cert,{(1,k):E.c*v for k,v in mark.items()},E.M):raise ArithmeticError('old mixed separator replay failed')
                out['original_certificate']=cert
            if batch_mixed:out['batch_profile']=self.old.batch_stats.copy()
            return out
    return Receiver()


def receiver_check():
    from check_monic_fm_fibres import Mixed
    from check_monic_fm_grade_pushforward import pair
    X=Mixed(5,5,5);Y=odd_receiver(X);C=Y.T;O=X.T;count=0
    for n,s,I,a in shapes(O,5,0):
        A=O.chart(5,n);e=list(A.z)
        if n:e[-1]=1
        e[C.C.t]=1;k=(n,s,(I,tuple(e),a));l,sg=C.C.mirror_key(k)
        if k>l:k=l
        if C.ispair(k) or not nondegenerate(O,n,k[2]):continue
        V=Y.column('u',k)
        if not V:continue
        for row,v in list(V.items())[:1]:assert Y.row(row).get(('u',k),0)%5==v%5;count+=1
        if count>=4:break
    assert count>=1
    print('PASS',count,'odd contracted receiver original-column pairings',flush=True)



def carry_moments(v,m):
    return tuple(sum(v[i]*q**j for i,q in enumerate(range(-2,3)))%m for j in range(3))


def moment_split(v,m):
    """Retain two original residual coordinates, not just the three moments."""
    a,b,c=carry_moments(v,m);half=pow(2,-1,m)
    return ((c-b)*half%m,(a-c)%m,(c+b)*half%m),(v[0]%m,v[4]%m)


def moment_join(section,residual,m):
    a,b,c=section;u,v=residual
    return (u,(a-3*u-v)%m,(b+3*u+3*v)%m,(c-u-3*v)%m,v)


def full_checks():
    from check_monic_fm_fibres import chart,Mixed
    from check_monic_fm_grade_pushforward import pair
    O=chart(1,1);C=Midpoint(O,5);cnt=0
    for n in (0,1):
        A=O.chart(5,n)
        for q in (0,1):
            for s in (0,1):
                keys=[(n,s,k) for k in A.basis(q,2 if s==0 else 0) if nondegenerate(O,n,k)]
                for sig in (1,-1):
                    rows={}
                    for k in keys:
                        for l,v in C.sub({k:1},sig).items():rows.setdefault(l,{})[k]=v
                    for l in keys:assert C.subrow(l,sig)==rows.get(l,{});cnt+=1
    print('PASS',cnt,'complete midpoint subrows',flush=True)
    rng=Random(369);cnt=0
    for m in (5,25,125):
        for _ in range(100):
            v=tuple(rng.randrange(m) for _ in range(5));s,r=moment_split(v,m)
            assert moment_join(s,r,m)==v;cnt+=1
            ss,rr=moment_split(v[::-1],m)
            assert ss==s[::-1] and rr==r[::-1];cnt+=1
            assert carry_moments(moment_join((0,0,0),r,m),m)==(0,0,0);cnt+=1
    print('PASS',cnt,'signed moment/residual reconstruction controls',flush=True)
    X=Mixed(5,5,5);Y=odd_receiver(X);C=Y.S;O=X.S;cnt=0
    for n,s,I,a in shapes(O,5,1):
        A=O.chart(5,n);e=list(A.z)
        if n:e[-1]=1
        e[C.C.t]=1;k=(n,s,(I,tuple(e),a));l,sg=C.C.mirror_key(k);k=min(k,l)
        if C.ispair(k) or not nondegenerate(O,n,k[2]):continue
        V=Y.column('x',k)
        if not V:continue
        for row,v in list(V.items())[:1]:assert Y.row(row).get(('x',k),0)%5==v%5;cnt+=1
        if cnt>=3:break
    assert cnt
    print('PASS',cnt,'odd mixed source-column transpose pairings',flush=True)



def acceptance_check():
    from check_monic_fm_fibres import Mixed
    X=Mixed(5,5,5);Y=odd_receiver(X);C=Y.T;O=X.T
    for n,s,I,a in shapes(O,5,0):
        A=O.chart(5,n);e=list(A.z);e[C.C.t]=1
        if n:e[-1]=1
        k=(n,s,(I,tuple(e),a));k=min(k,C.C.mirror_key(k)[0])
        if C.ispair(k):continue
        mark=diff(O,5,C.include(0,{k:1}))
        if not mark:continue
        out=Y.solve(mark,max_rows=6,max_rounds=3,max_nnz=5000,seed_rows=1,batch=2)
        assert out['status']=='MEMBER' and out['original_witness'];break
    else:raise AssertionError('no produced boundary')
    print('PASS produced-boundary MEMBER; original witness terms',len(out['original_witness']),flush=True)
    X=Mixed(25,5,5);E=EquivariantMixed(X);P=EqPullback(E);cnt=0;rng=Random(369)
    for n,s,I,a in shapes(X.S,5,2):
        A=X.S.chart(5,n);e=tuple(rng.randrange(m) for m in A.m);key=(n,s,(I,e,a))
        if not nondegenerate(X.S,n,key[2]):continue
        J=E.J({key:1})
        for row,v in list(J.items())[:2]:
            assert P.Jstar({row:1}).get(key,0)%5==v%5;cnt+=1
        if cnt>=4:break
    assert cnt>=4
    print('PASS',cnt,'nonzero original source-charge transpose pairings',flush=True)

if __name__=='__main__':
    check();extra_check();receiver_check();full_checks();acceptance_check()
