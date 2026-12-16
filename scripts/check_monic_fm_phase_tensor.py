"""Centered logarithmic phase tensor packets on the ORIGINAL monic bar.
DASHI midpoint, antipodal-five moments, phase pin, original root replay.
Phi, precision, centered de Rham and direct centered bar-face rows.
No independent division of low-filtration factors. No claim of AP199 decision.
"""
from copy import copy
from functools import lru_cache
from math import comb
from check_monic_fm_bar import add
from check_monic_fm_fibres import shapes, clean, nondegenerate, grade
from check_monic_fm_pullback import Pullback, monomial_fibre
from check_monic_fm_log_phase import phase_pull, balanced_carry
from check_monic_fm_phase_transport import phase_derivative_parents
from check_monic_fm_face_tensor import FaceTensor

class PhaseTensor:
    def __init__(self,O):
        self.O=O;self.t=len(O.m)
        if any(any(any(e) for e in u) for u in O.u):
            raise ValueError('requires independent constant monic base')
        if O.J>6 or O.w!=2:raise ValueError('weight2 J<=6 scope')
        self.root_candidates=0;self.root_confirmed=0;self.carry_stats={};self.root_pullback=Pullback(O)
        self.face=FaceTensor(O)

    def strip(self,k):
        I,e,a=k;t=self.t
        return tuple(i for i in I if i!=t),e[:t]+(0,)+e[t+1:],a[:t]+(0,)+a[t+1:]

    @lru_cache(maxsize=8192)
    def rootrow(self,g,h,n,I,a,target,kind):
        O=self.O;A=O.chart(g,n);t=self.t
        key=(I,A.z,a)
        if kind=='phi':
            B=A;V=[A.unitvec(j,5) for j in range(A.n)]
            terms=A.phi({key:1},0)
            # Preserve the extra weight digits for the eventual combined division.
            bound=copy(B);bound.N+=O.w;bound.out=B.mod
            replay=lambda k:A.phi({k:1},0)
        else:
            f=O.precision(g,h,n);B=f.B;V=f.vars
            terms=f.apply({key:1});bound=B
            replay=lambda k:f.apply({k:1})
        assert all(e[t]==0 and b[t]==0 and t not in K for K,e,b in terms)
        upper=tuple(0 if j==t else m-1 for j,m in enumerate(A.m))
        lower=(0,)*A.n;C=set()
        for (K,e,b),v in terms.items():
            if K==target[0] and v%bound.out:
                C.update(monomial_fibre(bound,V,upper,lower,e,b,target,v,self.carry_stats))
        self.root_candidates+=len(C);R={}
        for e in C:
            k=(I,e,a)
            if not nondegenerate(O,n,k):continue
            v=replay(k).get(target,0)%bound.out
            if v:R[e]=v
        self.root_confirmed+=len(R)
        return R

    @lru_cache(maxsize=8192)
    def root_drow(self,g,n,I,a,target):
        # Centered Y and all base roots are independent of T in this
        # chart. Use the original root differential (not a filtered FM
        # differential on the stripped shape, whose weight can be lower).
        O=self.O;A=O.chart(g,n);t=self.t
        C={e for e in self.root_pullback.term_fibres(g,n,1,I,a,'d',0,target) if e[t]==0}
        R={}
        for e in C:
            key=(I,e,a)
            if not nondegenerate(O,n,key):continue
            v=A.d({key:1}).get(target,0)%A.out
            if v:R[e]=v
        self.root_candidates+=len(C);self.root_confirmed+=len(R)
        return R

    def derivative_row(self,g,d,row):
        O=self.O;n,side,target=row;t=self.t;K,out,aout=target
        r=aout[t];b=out[t];eps=int(t in K);R={}
        for nn,s,I,a in self.source_shapes(g,d):
            if nn!=n or s!=side or len(I)+1!=len(K) or not set(I)<=set(K):continue
            j=next(i for i in K if i not in I)
            if j==t:
                if any(x!=y for i,(x,y) in enumerate(zip(a,aout)) if i!=t):continue
                c=phase_derivative_parents(b,r,g).get(a[t],0)
                if c:
                    key=(I,out,a)
                    if nondegenerate(O,n,key):
                        R[n,s,key]=(-1)**(s+sum(i<t for i in I))*c
            else:
                if a[t]!=r:continue
                Ir,_,ar=self.strip((I,O.chart(g,n).z,a))
                sign=(-1)**(s+int(eps and j>t))
                for er,v in self.root_drow(g,n,Ir,ar,self.strip(target)).items():
                    key=(I,er[:t]+(b,)+er[t+1:],a)
                    if nondegenerate(O,n,key):R[n,s,key]=sign*v
        return clean(O,R)

    def derivative_star(self,g,d,F):
        R={}
        for k,v in F.items():R=add(R,self.derivative_row(g,d,k),v)
        return clean(self.O,R)

    def other_star(self,g,d,F):
        """All centered non-Frobenius differential contributions."""
        return clean(self.O,add(self.face.star(g,d,F),self.derivative_star(g,d,F)))

    @lru_cache(maxsize=32)
    def source_shapes(self,g,d):return tuple(shapes(self.O,g,d))

    def packets(self,g,h,d,row,kind):
        O=self.O;n,bside,target=row;t=self.t;I,out,aout=target
        if kind=='phi' and bside!=1:return
        if kind=='phi' and g!=h:raise ValueError('Frobenius order mismatch')
        if kind=='rho' and g not in (h,5*h):raise ValueError('unsupported precision edge')
        B=O.chart(h,n);eps=int(t in I);r=aout[t];b=out[t];root_target=self.strip(target)
        k=5 if kind=='phi' else 1;div=5**O.w if kind=='phi' else 1
        if kind=='rho' and g==h:
            parent_rows={(b,r,eps):1}
        else:
            parent_rows=phase_pull(b,r,eps,g,h,k,O.J)
        for nn,s,K,a in self.source_shapes(g,d):
            if nn!=n or K!=I or s!=(0 if kind=='phi' else bside):continue
            j=a[t]
            if j>r:continue
            parents=[]
            for (aa,jj,ee),v in parent_rows.items():
                if jj!=j or ee!=eps:continue
                bb,q=balanced_carry(k*aa,h)
                assert bb==b
                parents.append((aa,q))
            # A degree>0 moment with q=0 legitimately contributes zero;
            # phase_pull drops these zero coefficients.
            if not parents:continue
            Ir,_,ar=self.strip((I,O.chart(g,n).z,a))
            scalar=(k*g//h)**j*k**eps*comb(r,j)
            for er,v in self.rootrow(g,h,n,Ir,ar,root_target,kind).items():
                num=(v*scalar)%(B.out*div)
                if num%div:raise ArithmeticError('combined divided Frobenius not integral')
                coeff=num//div
                if not coeff:continue
                # One root fibre, a signed parent family and ONE polynomial
                # moment degree. No per-parent original root acquisition.
                family=tuple(((n,s,(I,er[:t]+(aa,)+er[t+1:],a)),q) for aa,q in parents)
                yield coeff,r-j,family

    def row(self,g,h,d,row,kind):
        R={};O=self.O;t=self.t;n,s,k=row
        for c,power,family in self.packets(g,h,d,row,kind):
            for source,q in family:R[source]=R.get(source,0)+c*q**power
        if kind=='phi' and s==1 and grade(k)>=O.w:
            # Original comparison includes -can, identity in centered basis.
            source=(n,0,k);R[source]=R.get(source,0)-1
        return clean(O,R)

    def star(self,g,h,d,F,kind):
        R={}
        for k,v in F.items():R=add(R,self.row(g,h,d,k,kind),v)
        return clean(self.O,R)

    def packet_pair(self,g,h,d,row,kind,F):
        # Direct moment consumer; exact, keeps source coordinates available
        # for other consumers. Current persistent solver requests sparse rows.
        total=0
        for c,power,family in self.packets(g,h,d,row,kind):
            total+=c*sum(q**power*F.get(source,0) for source,q in family)
        n,s,k=row
        if kind=='phi' and s==1 and grade(k)>=self.O.w:
            total-=F.get((n,0,k),0)
        return total%(5**self.O.N)


class CenteredRhoPullback(Pullback):
    """Original-coordinate precision adjoint through centered factorization."""
    def __init__(self,O):
        super().__init__(O,phase_pin=True);self.tensor=PhaseTensor(O)
    @lru_cache(maxsize=8)
    def chart(self,g):
        from check_monic_fm_midpoint import Midpoint
        return Midpoint(self.O,g)
    def rstar(self,G,h,d,F):
        if G not in (h,5*h):return super().rstar(G,h,d,F)
        source=self.chart(G);target=self.chart(h)
        return source.encode_star(self.tensor.star(G,h,d,target.decode_star(F),'rho'))


def check():
    # Actual centered transpose comparison, including zero rows and low
    # root filtration supplied by phase. No CI; run with original dependencies.
    from check_monic_fm_fibres import chart,Mixed
    from check_monic_fm_pullback import all_keys
    from check_monic_fm_midpoint import Midpoint,odd_receiver
    from check_monic_fm_grade_pushforward import pair
    O=chart(1,1);P=Pullback(O);T=PhaseTensor(O)
    checks=0
    for g,h in ((5,1),(5,5)):
        C=Midpoint(O,g);D=Midpoint(O,h)
        for d in (0,1):
            for raw in all_keys(O,g,d+1):
                n,s,(I,e,a)=raw;ee=list(e);ee[T.t]=balanced_carry(e[T.t],g)[0];row=(n,s,(I,tuple(ee),a))
                F={row:1}
                expect=C.decode_star(P.dstar(g,d,C.encode_star(F)))
                got=clean(O,add(T.other_star(g,d,F),T.star(g,g,d,F,'phi')))
                assert expect==got,(g,d,row,expect,got);checks+=1
            for raw in all_keys(O,h,d):
                n,s,(I,e,a)=raw;ee=list(e);ee[T.t]=balanced_carry(e[T.t],h)[0];row=(n,s,(I,tuple(ee),a))
                expect=C.decode_star(P.rstar(g,h,d,D.encode_star({row:1})))
                got=T.row(g,h,d,row,'rho')
                assert expect==got,(g,h,d,row,expect,got);checks+=1
                F={key:i+1 for i,key in enumerate(got)}
                assert T.packet_pair(g,h,d,row,'rho',F)==pair(F,got,5);checks+=1
    X=Mixed(5,5,5);Y=odd_receiver(X,tensor_phase=True)
    paired=0
    for owner,C,O,g,d in [('x',Y.S,X.S,X.G,1),('u',Y.T,X.T,X.h,0)]:
        for n,s,I,a in shapes(O,g,d):
            A=O.chart(g,n);e=list(A.z);e[len(O.m)]=1
            if n:e[-1]=1
            k=(n,s,(I,tuple(e),a));l,sg=C.C.mirror_key(k);k=min(k,l)
            if C.ispair(k) or (k==l and sg==1) or not nondegenerate(O,n,k[2]):continue
            V=Y.column(owner,k)
            if not V:continue
            for row,v in list(V.items())[:1]:
                assert Y.row(row).get((owner,k),0)%5==v%5;paired+=1
            if paired>=4:break
    assert paired
    print('PASS',checks,'complete direct centered rows;',paired,'mixed odd column pairings')

if __name__=='__main__':check()
