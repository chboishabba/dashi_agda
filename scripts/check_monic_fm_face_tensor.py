"""Centered bar-face compiler; original monic root replay, integral phase charges.
No approximation of divided powers, no deletion of packet residuals.
"""
from functools import lru_cache
from math import comb
from check_monic_fm_bar import Map, add


def balanced(a,g):
    return (a+g//2)%g-g//2


@lru_cache(maxsize=128)
def stir2(n,k):
    if n==0:return int(k==0)
    if k<=0 or k>n:return 0
    return stir2(n-1,k-1)+k*stir2(n-1,k)


def phase_coefficient(j,l,r,half_sign,carry,m):
    """[gamma_r(L)] gamma_j(L) gamma_l(exp(hL)-1) exp(cL)."""
    if r<j+l:return 0
    return comb(r,j)*sum(comb(r-j,k)*stir2(k,l)*pow(half_sign,k,m)*pow(carry,r-j-k,m)
                         for k in range(l,r-j+1))%m


class FaceTensor:
    def __init__(self,O,inverse=None,shape_fn=None):
        if any(any(any(e) for e in u) for u in O.u):raise ValueError('independent constant monic base required')
        if inverse is None:
            from check_monic_fm_pullback import monomial_fibre
            inverse=monomial_fibre
        if shape_fn is None:
            from check_monic_fm_fibres import shapes
            shape_fn=shapes
        self.O=O;self.t=len(O.m);self.inverse=inverse;self.shape_fn=shape_fn
        self.stats={};self.root_candidates=0

    def valid(self,n,k):
        I,e,a=k
        return all(e[i] or a[i] or i in I for i in range(self.t+1,self.t+1+n))

    def strip(self,k):
        I,e,a=k;t=self.t
        return tuple(i for i in I if i!=t),e[:t]+(0,)+e[t+1:],a[:t]+(0,)+a[t+1:]

    @lru_cache(maxsize=64)
    def rootmap(self,g,n,i):
        if g%2!=1:raise ValueError("odd phase order required")
        O=self.O;t=self.t;f=O.face(g,n,i)
        endpoint=t+1 if i==0 else t+n if i==n else None
        if endpoint is None:return f,endpoint,0
        V=list(f.vars);rel=list(f.rel)
        V[endpoint]=O.Z(f.B);rel[endpoint]=None
        return Map(f.A,f.B,V,rel),endpoint,-1 if i==0 else 1

    def branches(self,g,n,i,I,a):
        """Root shape, endpoint PD degree, form replacement and exterior sign."""
        f,E,sig=self.rootmap(g,n,i);t=self.t;eps=int(t in I)
        Ir=tuple(k for k in I if k!=t);ar=list(a);ar[t]=0
        l=ar[E] if E is not None else 0
        if E is not None:ar[E]=0
        # Move the original phase form to the front before mapping roots.
        yield Ir,tuple(ar),l,False,eps,(-1)**sum(k<t for k in I) if eps else 1
        if E is not None and E in I and not eps:
            # Replace endpoint dY by (sig/2) Z dlog T, moving it to front.
            yield tuple(k for k in Ir if k!=E),tuple(ar),l,True,1,(-1)**I.index(E)

    @lru_cache(maxsize=4096)
    def root_image(self,g,n,i,I,a,e,l,replace):
        f,_,_=self.rootmap(g,n,i);B=f.B
        Z=B.mon(self.O.Z(B));factor=B.pow(Z,g*l+int(replace))
        R={}
        for (K,b,c),v in f.apply({(I,e,a):1}).items():
            R=add(R,B.form(B.mul(factor,{(b,c):v}),K))
        return B.clean(R,B.out)

    @lru_cache(maxsize=4096)
    def root_parents(self,g,n,i,I,a,l,replace,target):
        f,_,_=self.rootmap(g,n,i);A,B=f.A,f.B;t=self.t
        upper=tuple(0 if j==t else m-1 for j,m in enumerate(A.m));lower=(0,)*A.n
        candidates=set()
        for (K,b,c),v in self.root_image(g,n,i,I,a,A.z,l,replace).items():
            if K==target[0]:candidates.update(self.inverse(B,f.vars,upper,lower,b,c,target,v,self.stats))
        self.root_candidates+=len(candidates)
        return {e:v for e in candidates if (v:=self.root_image(g,n,i,I,a,e,l,replace).get(target,0))}

    def phase_shift(self,g,E,sig,I,e):
        return sig*(e[E]+int(E in I)) if E is not None else 0

    def column(self,g,n,i,key):
        """Direct centered single-face image (before total-complex sign)."""
        O=self.O;t=self.t;I,e,a=key;f,E,sig=self.rootmap(g,n,i);B=f.B;m=B.out
        _,er,_=self.strip(key);z=self.phase_shift(g,E,sig,I,e)
        raw=e[t]+z*((g+1)//2);b=balanced(raw,g);carry=(raw-b)//g-z*pow(2,-1,m)
        R={}
        for Ir,ar,l,repl,eps,sign in self.branches(g,n,i,I,a):
            if repl:sign*=sig*pow(2,-1,m)
            for (K,ee,aa),v in self.root_image(g,n,i,Ir,ar,er,l,repl).items():
                sg=sign*(-1)**(eps*sum(k<t for k in K));J=tuple(sorted(K+((t,) if eps else ())))
                for r in range(a[t]+l,B.J-len(J)-sum(aa)):
                    c=phase_coefficient(a[t],l,r,sig*pow(2,-1,m),carry,m)
                    k=(J,ee[:t]+(b,)+ee[t+1:],aa[:t]+(r,)+aa[t+1:])
                    R[k]=R.get(k,0)+sg*v*c
        return B.clean(R,m)

    @lru_cache(maxsize=32)
    def source_shapes(self,g,d):return tuple(self.shape_fn(self.O,g,d))

    @lru_cache(maxsize=4096)
    def face_row(self,g,n,i,side,target):
        """All centered parents: root pull once, unique phase exponent per root."""
        t=self.t;K,out,b=target;f,E,sig=self.rootmap(g,n,i);B=f.B;m=B.out
        eps=int(t in K);root_target=self.strip(target);d=len(K)+side-n;R={}
        for nn,s,I,a in self.source_shapes(g,d):
            if nn!=n or s!=side or len(I)!=len(K):continue
            for Ir,ar,l,repl,ee,sign in self.branches(g,n,i,I,a):
                if ee!=eps or a[t]+l>b[t]:continue
                if repl:sign*=sig*pow(2,-1,m)
                sign*=(-1)**(eps*sum(k<t for k in root_target[0]))
                for er,v in self.root_parents(g,n,i,Ir,ar,l,repl,root_target).items():
                    z=self.phase_shift(g,E,sig,I,er);shift=z*((g+1)//2)
                    p=balanced(out[t]-shift,g);carry=(p+shift-out[t])//g-z*pow(2,-1,m)
                    k=(I,er[:t]+(p,)+er[t+1:],a)
                    if not self.valid(n,k):continue
                    c=phase_coefficient(a[t],l,b[t],sig*pow(2,-1,m),carry,m)
                    R[k]=R.get(k,0)+sign*v*c
        return B.clean(R,m)

    def star(self,g,d,F):
        R={}
        for (n,s,k),v in F.items():
            if n>=2:continue
            assert len(k[0])+s-n==d+1
            for i in range(n+2):
                for key,c in self.face_row(g,n+1,i,s,k).items():
                    j=(n+1,s,key);R[j]=R.get(j,0)+v*c*(-1)**(len(k[0])+s+i)
        return {k:v%(5**self.O.N) for k,v in R.items() if v%(5**self.O.N)}
