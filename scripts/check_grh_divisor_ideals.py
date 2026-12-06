"""Finite divisor ideal arithmetic on Y^q=F over a prime field.
Bound H represents H O subset I subset H^-1 O. No support factoring.
Infinity vector/reduction and simultaneous product algebra not included.
"""
from check_grh_field_acquisition import trim, mul, sub, divrem, rref, gcd
from check_grh_norm_sections import kernel, combine
from sympy import Matrix


class Cover:
    def __init__(self,p,q,F):
        self.p,self.q,self.F=p,q,F
        assert F[-1]==1 and gcd(F,trim([i*F[i] for i in range(1,len(F))],p),p)==[1]
    def zero(self):return [[] for _ in range(self.q)]
    def scalar(self,a):return [a]+[[] for _ in range(self.q-1)]
    def scale(self,a,h):return [mul(v,h,self.p) for v in a]
    def times(self,a,b):
        p,q=self.p,self.q;c=self.zero()
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                w=mul(u,v,p);k=i+j
                if k>=q:k-=q;w=mul(w,self.F,p)
                c[k]=sub(c[k],[-x for x in w],p)
        return c
    def pack(self,a,H):
        d=len(H)-1;v=[]
        for x in a:
            r=divrem(x,H,self.p)[1];v+=r+[0]*(d-len(r))
        return v
    def unpack(self,v,H):
        d=len(H)-1;return [trim(v[j*d:(j+1)*d],self.p) for j in range(self.q)]
    def span(self,vs,n):
        a,piv=rref(vs,self.p,n);return a[:len(piv)]
    def orth(self,vs,n):return kernel(vs,self.p,n)
    def meet(self,a,b,n):return self.orth(self.span(self.orth(a,n)+self.orth(b,n),n),n)
    def ideal(self,H,generators):
        # supplied generators are numerators over H; H O is implicit.
        return Ideal(self,H,generators)
    def unit(self):return self.ideal([1],[])
    def point(self,a,b):
        p=self.p;H=[-a%p,1]
        assert divrem(self.F,H,p)[1]==trim([pow(b,self.q,p)],p)
        Y=self.scalar([-b%p]);Y[1]=[1]
        return self.ideal(H,[self.scalar(mul(H,H,p)),self.scale(Y,H)])
    def ramification(self,a):
        H=[-a%self.p,1];assert not divrem(self.F,H,self.p)[1]
        Y=self.zero();Y[1]=[1]
        return self.ideal(H,[self.scalar(mul(H,H,self.p)),self.scale(Y,H)])


class Ideal:
    def __init__(self,C,H,gens):
        self.C,self.H=C,H; p=C.p; self.M=mul(H,H,p);self.n=C.q*(len(self.M)-1)
        self.basis=C.span([C.pack(g,self.M) for g in gens],self.n)
        X=C.scalar([0,1]);Y=C.zero();Y[1]=[1]
        while True:
            vs=self.basis+[C.pack(C.times(C.unpack(v,self.M),u),self.M) for v in self.basis for u in (X,Y)]
            new=C.span(vs,self.n)
            if len(new)==len(self.basis):break
            self.basis=new
    def generators(self):return [self.C.unpack(v,self.M) for v in self.basis]+[self.C.scalar(self.M)]
    def embed(self,H):
        C=self.C; k,r=divrem(H,self.H,C.p);assert not r
        return C.ideal(H,[C.scale(v,k) for v in self.generators()])
    def product(self,b):
        C=self.C;H=mul(self.H,b.H,C.p)
        return C.ideal(H,[C.times(u,v) for u in self.generators() for v in b.generators()])
    def sum(self,b):
        C=self.C;H=mul(self.H,b.H,C.p);u,v=self.embed(H),b.embed(H)
        return C.ideal(H,[C.unpack(w,u.M) for w in u.basis+v.basis])
    def intersect(self,b):
        C=self.C;H=mul(self.H,b.H,C.p);u,v=self.embed(H),b.embed(H)
        return C.ideal(H,[C.unpack(w,u.M) for w in C.meet(u.basis,v.basis,u.n)])
    def inverse(self):
        C=self.C;gens=self.generators();columns=[]
        for j in range(self.n):
            v=[0]*self.n;v[j]=1;u=C.unpack(v,self.M)
            columns.append([x for g in gens for x in C.pack(C.times(u,g),self.M)])
        ns=kernel([list(r) for r in zip(*columns)],C.p,self.n)
        return C.ideal(self.H,[C.unpack(v,self.M) for v in ns])
    def sigma(self,zeta):
        C=self.C;p=C.p
        return C.ideal(self.H,[[[x*pow(zeta,-j,p)%p for x in a] for j,a in enumerate(g)] for g in self.generators()])
    def equals(self,b):
        C=self.C;H=mul(self.H,b.H,C.p);return self.embed(H).basis==b.embed(H).basis
    def push_positive(self):
        # O/(I intersect O) computed directly in O/H O.
        C,H=self.C,self.H; p=C.p;n=C.q*(len(H)-1)
        if n==0:return [1]
        orth=C.orth(self.basis,self.n);cols=[]
        for j in range(n):
            v=[0]*n;v[j]=1;w=C.pack(C.scale(C.unpack(v,H),H),self.M)
            cols.append([sum(x*y for x,y in zip(r,w))%p for r in orth])
        # Empty condition matrix is a valid full kernel.
        B=kernel([list(r) for r in zip(*cols)],p,n);B,piv=rref(B,p,n)
        free=[i for i in range(n) if i not in piv]
        def reduce(v):
            for i,j in enumerate(piv):v=[(x-v[j]*y)%p for x,y in zip(v,B[i])]
            return [v[i] for i in free]
        mat=[]
        for j in free:
            v=[0]*n;v[j]=1;mat.append(reduce(C.pack(C.times(C.scalar([0,1]),C.unpack(v,H)),H)))
        if not mat:return [1]
        # Integer characteristic polynomial reduced modulo p; exact determinant.
        return [int(x)%p for x in reversed(Matrix(mat).charpoly().all_coeffs())]
    def compression(self):
        return self.push_positive(),self.inverse().push_positive()
    def compress(self):
        C=self.C;H=mul(*self.compression(),C.p);gens=[]
        for g in self.generators():
            v=[]
            for a in g:
                b,r=divrem(mul(a,H,C.p),self.H,C.p);assert not r;v.append(b)
            gens.append(v)
        return C.ideal(H,gens)


def orbit_max(E,zeta):
    # Finite ideal part of the actual maximum of orbit partial sums.
    C=E.C;O=C.unit();V=O;S=O;T=E
    for j in range(C.q):
        S=S.product(T).compress()
        if j<C.q-1:V=V.intersect(S).compress()
        T=T.sigma(zeta)
    assert S.equals(O)
    assert V.product(V.sigma(zeta).inverse()).equals(E)
    return V


def ramified_leading(C,numer,den):
    """Simultaneous valuation + residue over F. A differing valuation
    returns a proper factor instead of decomposing the unknown roots.
    """
    F,p,q=C.F,C.p,C.q
    def order(a):
        assert a;v=0
        while True:
            g=gcd(a,F,p)
            if g==[1]:return v,divrem(a,F,p)[1],None
            if g!=F:return 0,[],g
            a,r=divrem(a,F,p);assert not r;v+=1
    terms=[]
    for j,a in enumerate(numer):
        if not a:continue
        v,u,g=order(a)
        if g:return None,None,g
        terms.append((q*v+j,u))
    assert terms
    v,u=min(terms,key=lambda t:t[0]);d,w,g=order(den)
    if g:return None,None,g
    # inverse via Fermat in the split algebra (F totally split precondition).
    from check_grh_field_acquisition import mpow
    inv=mpow(w,p-2,F,p)
    assert divrem(mul(inv,w,p),F,p)[1]==[1]
    return v-q*d,divrem(mul(u,inv,p),F,p)[1],None


def label_factor(C,val,unit,gamma,zeta):
    # gamma^q is the common qth-power residue, an explicit input.
    from check_grh_field_acquisition import mpow
    p,q,F=C.p,C.q,C.F
    assert gamma and mpow(unit,q,F,p)==[pow(gamma,q,p)]
    for j in range(q):
        g=gcd(F,sub(unit,[gamma*pow(zeta,j,p)%p],p),p)
        if g==F:return (val-j)%q,None
        if g!=[1]:return None,g
    raise AssertionError('no label')


def main():
    count=0
    for p,q,F,z in ((7,3,[0,2,4,1],2),(13,3,[0,2,10,1],3)):
        C=Cover(p,q,F);O=C.unit();P=C.ramification(0);Q=C.ramification(1)
        assert P.push_positive()==[0,1] and Q.push_positive()==[p-1,1]
        assert P.inverse().inverse().equals(P)
        assert P.product(P.inverse()).equals(O)
        assert P.sum(Q).equals(O)
        assert P.intersect(Q).equals(P.product(Q))
        assert P.sigma(z).equals(P)
        assert P.product(Q.inverse()).compression()==([0,1],[p-1,1])
        A=P
        for _ in range(q-1):A=A.product(P)
        H=[0,1];principal=C.ideal(H,[C.scalar(mul(H,H,p))])
        assert A.equals(principal)
        assert A.push_positive()==[0]*q+[1]
        assert P.product(Q.inverse()).compress().equals(P.product(Q.inverse()))
        count+=10
    C=Cover(7,3,[0,2,4,1]);z=2
    # Find a rational unramified point only in the test fixture.
    a,b=next((a,b) for a in range(7) for b in range(1,7) if divrem(C.F,[-a,1],7)[1]==[pow(b,3,7)])
    P=C.point(a,b);E=P.product(P.sigma(z).inverse()).compress();assert not E.equals(C.unit())
    V=orbit_max(E,z);assert V.product(V.sigma(z).inverse()).equals(E);count+=2
    Y=C.zero();Y[1]=[1]
    assert ramified_leading(C,Y,[1])==(1,[1],None)
    assert ramified_leading(C,C.scalar(C.F),[1])==(3,[1],None)
    assert ramified_leading(C,C.scalar(C.F),C.F)==(0,[1],None)
    assert ramified_leading(C,C.scalar([0,1]),[1])[2]==[0,1]
    assert label_factor(C,0,[1],1,z)==(0,None)
    # interpolation values 1,2,4 at roots 0,1,2: 1 + 4X + 4X² mod 7.
    unit=[1,4,4];assert label_factor(C,0,unit,1,z)[1] is not None
    count+=6
    print('PASS ideal_checks=',count,sep='')
if __name__=='__main__':main()
