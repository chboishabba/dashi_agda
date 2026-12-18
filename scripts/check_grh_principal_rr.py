"""Exact prime-field cyclic-cover principal divisors, RR and circuit replay.
Research reference; monic squarefree F, q prime != p, q|deg F, zeta primitive.
"""
from dataclasses import dataclass
from check_grh_field_acquisition import trim, mul, divrem, rref, gcd
from check_grh_norm_sections import kernel, series_root, series_mul
from check_grh_divisor_ideals import Cover, ramified_leading
import sympy as S


def product_norm(C,A,zeta):
    r=C.scalar([1])
    for i in range(C.q):
        r=C.times(r,[[x*pow(zeta,i*j,C.p)%C.p for x in a] for j,a in enumerate(A)])
    assert r[0] and not any(r[1:])
    return r[0]


def expansions(C,zeta,L):
    assert (len(C.F)-1)%C.q==0 and L>0
    u=series_root(C.F[::-1],C.q,C.p,L)
    powers=[[1]+[0]*(L-1)]
    for _ in range(1,C.q):powers.append(series_mul(powers[-1],u,C.p,L))
    return powers


def infinity(C,A,B,zeta):
    p,q=C.p,C.q;m=(len(C.F)-1)//q
    assert B and any(A)
    M=max(len(a)-1+j*m for j,a in enumerate(A) if a)
    norm=product_norm(C,A,zeta)
    L=q*M-(len(norm)-1)+1
    assert L>0
    powers=expansions(C,zeta,L);out=[]
    for i in range(q):
        v=[0]*L
        for j,a in enumerate(A):
            if not a:continue
            shift=M-(len(a)-1+j*m)
            for k,c in enumerate(series_mul(a[::-1],powers[j],p,L-shift) if shift<L else []):
                v[shift+k]=(v[shift+k]+c*pow(zeta,i*j,p))%p
        h=next(k for k,c in enumerate(v) if c)
        out.append(len(B)-1-M+h)
    assert sum(out)==q*(len(B)-1)-(len(norm)-1)
    return tuple(out)


@dataclass
class Div:
    I: object
    w: tuple
    def degree(self):
        a,b=self.I.compression();return len(a)-len(b)+sum(self.w)
    def size(self):
        a,b=self.I.compression();return len(a)+len(b)-2+sum(map(abs,self.w))
    def add(self,d):return Div(self.I.product(d.I).compress(),tuple(a+b for a,b in zip(self.w,d.w)))
    def neg(self):return Div(self.I.inverse().compress(),tuple(-a for a in self.w))
    def equal(self,d):return self.w==d.w and self.I.equals(d.I)
    def sigma(self,zeta):return Div(self.I.sigma(zeta),self.w[-1:]+self.w[:-1])
    def effective(self):return self.I.inverse().push_positive()==[1] and min(self.w)>=0


def zero(C):return Div(C.unit(),(0,)*C.q)


def principal(C,A,B,zeta):
    n=product_norm(C,A,zeta);p=C.p
    H=mul(B,n,p);H=[v*pow(H[-1],-1,p)%p for v in H]
    u,r=divrem(H,B,p);assert not r
    d=Div(C.ideal(H,[C.scale(A,u)]).compress(),infinity(C,A,B,zeta))
    assert d.degree()==0
    return d


def rr(D,zeta,ell=0):
    C=D.I.C;p,q=C.p,C.q;m=(len(C.F)-1)//q
    I=D.I.inverse().compress();H=I.H;dh=len(H)-1
    w=list(D.w);w[0]+=ell;M=max(w)
    cols=[(j,k) for j in range(q) for k in range(max(0,dh+M-j*m+1))]
    if not cols:return []
    L=max(w)-min(w)+1;P=expansions(C,zeta,L)
    orth=C.orth(I.basis,I.n);vectors=[]
    for j,k in cols:
        A=C.zero();A[j]=[0]*k+[1];v=C.pack(A,I.M)
        fin=[sum(a*b for a,b in zip(v,r))%p for r in orth]
        # impose numerator/H infinity valuation >= -w_i.
        # Since H is monic, equivalently the numerator has no terms
        # z^e with e < -dh-w_i. No denominator series needed.
        inf=[]
        for i in range(q):
            shift=dh+M-k-j*m
            for t in range(M-w[i]):
                inf.append(P[j][t-shift]*pow(zeta,i*j,p)%p if t>=shift else 0)
        vectors.append(fin+inf)
    bs=kernel([list(r) for r in zip(*vectors)],p,len(cols));out=[]
    for v in bs:
        A=C.zero()
        for (j,k),c in zip(cols,v):
            if c:
                A[j]+=[0]*max(0,k+1-len(A[j]));A[j][k]=c
        out.append((A,H))
    return out


def reduce(D,zeta):
    C=D.I.C;g=(C.q-1)*(len(C.F)-3)//2
    assert D.degree()==0
    A,B=rr(D,zeta,g)[0];R=D.add(principal(C,A,B,zeta))
    W=list(R.w);W[0]+=g
    assert Div(R.I,tuple(W)).effective() and R.size()<=2*g
    return R,(A,B)


def principal_witness(D,zeta):
    assert D.degree()==0
    bs=rr(D,zeta)
    if not bs:return None
    A,B=bs[0];assert D.add(principal(D.I.C,A,B,zeta)).equal(zero(D.I.C))
    return A,B # div(a)=-D


class Circuit:
    def __init__(self,C,zeta):self.C,self.zeta,self.nodes=C,zeta,[]
    def node(self,op,*args):self.nodes.append((op,args));return len(self.nodes)-1
    def leaf(self,f):return self.node('leaf',f)
    def join(self,a,b):return self.node('mul',a,b)
    def inv(self,a):return self.node('inv',a)
    def valunit(self,root):
        C=self.C;p=C.p;F=C.F;vals=[]
        from check_grh_field_acquisition import mpow
        for op,args in self.nodes[:root+1]:
            if op=='leaf':
                v,u,g=ramified_leading(C,*args[0])
                if g:return None,None,g
            elif op=='mul':
                a,b=map(vals.__getitem__,args);v=a[0]+b[0];u=divrem(mul(a[1],b[1],p),F,p)[1]
            else:
                a=vals[args[0]];v=-a[0];u=mpow(a[1],p-2,F,p)
                assert divrem(mul(u,a[1],p),F,p)[1]==[1]
            vals.append((v,u))
        return *vals[root],None


def binary_principal(D,W,zeta):
    # Construct Z=D-sigma D-W, with W binary infinity coefficients.
    C=D.I.C;assert sum(W)==0
    circ=Circuit(C,zeta)
    def red(d):
        r,a=reduce(d,zeta);return r,circ.leaf(a)
    def combine(a,b):
        r,i=red(a[0].add(b[0]));return r,circ.join(circ.join(a[1],b[1]),i)
    acc=red(D.add(D.sigma(zeta).neg()))
    for j,n in enumerate(W[1:],1):
        if not n:continue
        v=[0]*C.q;v[0]=1 if n>0 else -1;v[j]=-v[0]
        a=red(Div(C.unit(),tuple(v)));k=abs(n)
        while k:
            if k&1:acc=combine(acc,a)
            k>>=1
            if k:a=combine(a,a)
    f=principal_witness(acc[0],zeta)
    if f is None:return None
    return circ,circ.inv(circ.join(acc[1],circ.leaf(f)))


def simultaneous(C,Tpoly,H,gens):
    # All inputs as polynomials in T,X,Y, with generators already
    # multiplied by component bound H. Tpoly monic split squarefree.
    T,X,Y=S.symbols('T X Y');p=C.p;s=len(Tpoly)-1;b=len(gens)
    assert p>s*(b-1)
    assert gcd(Tpoly,trim([i*Tpoly[i] for i in range(1,len(Tpoly))],p),p)==[1]
    from check_grh_field_acquisition import mpow
    assert mpow([0,1],p,Tpoly,p)==divrem([0,1],Tpoly,p)[1]
    pol=sum(c*T**i for i,c in enumerate(Tpoly));curve=Y**C.q-sum(c*X**i for i,c in enumerate(C.F))
    def norm(a):return S.resultant(pol,a,T)
    def coeff(a):
        P=S.Poly(a,X,modulus=p);return trim([int(P.nth(i)) for i in range(max(0,int(P.degree())+1))],p) if not P.is_zero else []
    Hstar=coeff(norm(H));assert Hstar and Hstar[-1]==1
    vs=[]
    for a in range(s*(b-1)+1):
        r=S.rem(norm(sum(a**j*g for j,g in enumerate(gens))),curve,Y)
        vs.append([coeff(S.expand(r).coeff(Y,j)) for j in range(C.q)])
    return C.ideal(Hstar,vs).compress()


def norm_target(D,x):
    C=D.I.C;p=C.p;f=C.F
    a,b=D.I.compression();g=gcd(a,b,p);a=divrem(a,g,p)[0];b=divrem(b,g,p)[0]
    def at(poly):
        v=0;H=[-x%p,1]
        while not divrem(poly,H,p)[1]:poly=divrem(poly,H,p)[0];v+=1
        return v,divrem(poly,H,p)[1][0]
    av,au=at(a);bv,bu=at(b);_,fu=at(f)
    c=bu*pow(au,-1,p)*pow(fu,av-bv,p)%p
    return [c*u%p for u in a],b


def lambda_divide(D,x,zeta,solver):
    C=D.I.C;p=C.p;q=C.q
    assert D.degree()==0
    G,B=norm_target(D,x);A,H=solver(C,G,B,zeta)
    norm=product_norm(C,A,zeta);hp=[1]
    for _ in range(q):hp=mul(hp,H,p)
    assert mul(norm,B,p)==mul(G,hp,p)
    E=D.add(principal(C,A,H,zeta).neg());V=zero(C);S=zero(C);T=E
    for i in range(q):
        S=S.add(T)
        if i<q-1:V=Div(V.I.intersect(S.I).compress(),tuple(max(a,b) for a,b in zip(V.w,S.w)))
        T=T.sigma(zeta)
    assert S.equal(zero(C)) and V.add(V.sigma(zeta).neg()).equal(E) and V.effective()
    P=Div(C.ramification(x),(0,)*q);n=V.degree()
    for _ in range(n):V=V.add(P.neg())
    R,_=reduce(V,zeta)
    assert principal_witness(D.add(R.add(R.sigma(zeta).neg()).neg()),zeta) is not None
    return R


def restricted_solver(C,G,B,zeta):
    from check_grh_norm_sections import norm_sections
    assert B==[1] and G[-1]==1 and G[0]==1 and G[1:]==C.F[1:] and C.F[0]==0
    h,_=norm_sections(C.p,C.q,zeta,C.F,G,[1],[C.p-1])
    def coeff(f):return trim([int(f.to_dict().get((i,),0)) for i in range(int(f.degree())+1)],C.p) if f else []
    ds=[coeff(v.denom) for v in h];H=[1]
    for d in ds:H=mul(H,d,C.p)
    A=[]
    for v,d in zip(h,ds):A.append(mul(coeff(v.numer),divrem(H,d,C.p)[0],C.p))
    return A,H


def replay_divisor(circ,root):
    # Small diagnostic only; the production circuit never expands divisors.
    vs=[]
    for op,args in circ.nodes[:root+1]:
        if op=='leaf':v=principal(circ.C,*args[0],circ.zeta)
        elif op=='mul':v=vs[args[0]].add(vs[args[1]])
        else:v=vs[args[0]].neg()
        vs.append(v)
    return vs[root]


def main():
    count=0
    for p,F,z in ((7,[0,2,4,1],2),(13,[0,2,10,1],3)):
        C=Cover(p,3,F);O=zero(C);Y=C.zero();Y[1]=[1]
        for A,B in ((Y,[1]),(C.scalar([0,1]),[1]),(C.scalar([1]),[0,1]),([[0,1],[1],[]],[1]),([[0,1],[1],[]],[0,1])):
            d=principal(C,A,B,z);assert principal_witness(d,z) is not None
            r,_=reduce(d,z);assert r.degree()==0 and r.size()<=2
            count+=1
        d=Div(C.ramification(0),( -1,0,0));r,_=reduce(d,z);assert r.degree()==0
        assert len(rr(O,z))==1
        assert principal_witness(d,z) is None
        A=[[0,p-1],[1],[]];assert infinity(C,A,[1],z)==(0,-1,-1)
        a=[[x*pow(z,-j,p)%p for x in v] for j,v in enumerate(A)]
        assert principal(C,A,[1],z).sigma(z).equal(principal(C,a,[1],z))
        count+=5
    C=Cover(13,3,[0,2,10,1]);z=3
    T,X,Y=S.symbols('T X Y');F=C.F
    I=simultaneous(C,F,X-T,[(X-T)**2,(X-T)*Y])
    assert I.equals(principal(C,[[],[1],[]],[1],z).I)
    count+=1
    # W from div(Y-X+a) minus finite part: choose infinity-only principal
    # using finite-field elliptic group torsion, not assumed order.
    D=zero(C); W=(1,-1,0); found=None
    for k in range(1,30):
        d=Div(C.unit(),tuple(k*x for x in W))
        if principal_witness(d,z) is not None:found=k;break
    assert found
    small=binary_principal(D,tuple(found*x for x in W),z);assert small
    assert replay_divisor(*small).equal(Div(C.unit(),tuple(-found*x for x in W)))
    k=found*(1<<12);out=binary_principal(D,tuple(k*x for x in W),z);assert out
    circ,root=out;v,u,g=circ.valunit(root)
    assert (g is not None and 1<len(g)<len(C.F) and not divrem(C.F,g,C.p)[1]) or v==0
    C=Cover(7,3,[0,2,4,1]);z=2
    Q=Div(C.point(3,(-pow(z,-1,7))%7),(0,0,0))
    D=principal(C,[[1],[1],[]],[1],z).add(Q.add(Q.sigma(z).neg()))
    assert norm_target(D,0)==([1,2,4,1],[1])
    R=lambda_divide(D,0,z,restricted_solver);assert R.size()<=2
    print(f'PASS divisor_rr={count} binary_circuit_nodes={len(circ.nodes)} torsion_fixture={found} label_split={g is not None} integrated_lambda=1')

if __name__=='__main__':main()
