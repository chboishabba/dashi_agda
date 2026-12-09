"""Exact sparse polynomial-ball assembly of the actual reduced delay tangent.
Uses rational metric inverses and rational enclosures of sqrt(2), not the
binary64 analytic tangent as a source of certified coefficients.
"""
import sympy as S
import hashlib
from functools import lru_cache
from solar_steelman_history_harmonic_enclosure import Ball,trig,rat,norm,s,ratios,lower_bernstein
from solar_steelman_boundary_weld import branch

_inverse_cache=None

def configure_inverse_cache(cache):
    global _inverse_cache
    _inverse_cache=cache
    inverse.cache_clear()

@lru_cache(maxsize=16)
def inverse(M):
    from solar_steelman_whitney_lift import solve
    if _inverse_cache is None:return M.inv(method='DM')
    # Bind the persistent solve to the exact input matrix, not its label.
    raw=repr((M.shape,sorted((i,j,str(v)) for (i,j),v in M.todok().items())))
    key=hashlib.sha256(raw.encode()).hexdigest()
    chunks=[]
    for lo in range(0,M.rows,8):
        hi=min(M.rows,lo+8)
        def build():
            B=S.eye(M.rows)[:,lo:hi];X=solve(M,B)
            if M*X!=B:raise ValueError('exact inverse column residual')
            return [[str(v) for v in row] for row in X.tolist()]
        obj=_inverse_cache(f'inverse-{key}-{lo}-{hi}',build)
        X=S.Matrix([[S.Rational(v) for v in row] for row in obj])
        if X.shape!=(M.rows,hi-lo):raise ValueError('inverse partition shape')
        chunks.append(X)
    return S.Matrix.hstack(*chunks).as_immutable()

def metric_inverse(M):return inverse(S.ImmutableMatrix(M))

@lru_cache(maxsize=1)
def sqrt2():
    # Consecutive decimal rational bounds checked by squaring.
    lo=S.Rational(1414213562373095048801688724209,10**30)
    hi=lo+S.Rational(1,10**30)
    assert lo**2<2<hi**2
    return Ball((lo+hi)/2,(hi-lo)/2)

@lru_cache(maxsize=128)
def local_trig(lo,hi,w,degree):
    C0,Z0=trig(lo,lo,w,max(96,degree))
    C0,Z0=C0.rounded(),Z0.rounded()
    C,Z=trig(0,hi-lo,w,degree)
    return (C0*C-Z0*Z).truncate(degree).rounded(),(Z0*C+C0*Z).truncate(degree).rounded()

def local_ratios(c,lo,hi,degree):
    from solar_steelman_history_exact_bounds import ratio_bounds
    lower,_,_=ratio_bounds(c)
    store=Ball(c[0]);derivative=Ball(0)
    for k in range(1,5):
        assert S.expand(c[-k]-S.conjugate(c[k]))==0
        co,si=local_trig(lo,hi,k,degree)
        v=c[k];w=S.I*k*v
        store=store+2*(S.re(v)*co-S.im(v)*si)
        derivative=derivative+2*(S.re(w)*co-S.im(w)*si)
    store,derivative=store.rounded(),derivative.rounded()
    # Local store positivity is far stronger than the global one-unit floor.
    # Bernstein min of the centre minus its uniform error is certified.
    lower=max(lower,lower_bernstein(store.p)-store.e)
    assert lower>0
    inv=store.inverse(lower,4).truncate(degree).rounded()
    return inv,(derivative*inv).truncate(degree).rounded()

def wave(pair,lo,hi,degree,derivative=0,indices=None):
    C1,Z1=local_trig(lo,hi,1,degree);C2,Z2=local_trig(lo,hi,2,degree)
    a,b=pair[1];c,d=pair[2]
    out=[]
    for i in (range(len(a)) if indices is None else indices):
        v=S.expand((1+S.I)*(a[i]+S.I*b[i])*S.I**derivative)
        u=S.expand((c[i]+S.I*d[i])*(2*S.I)**derivative)
        out.append((S.re(v)*C1-S.im(v)*Z1+sqrt2()*(S.re(u)*C2-S.im(u)*Z2)).truncate(degree).rounded())
    return out

class Sparse:
    def __init__(self,rows,cols,degree,structural=False):
        self.rows,self.cols,self.degree=rows,cols,degree;self.data={};self.structural=structural
    def add(self,i,j,v):
        if self.structural:
            self.data[i,j]=self.data.get((i,j),S.S.Zero)+S.sympify(v)
            return
        if not isinstance(v,Ball):v=Ball(v)
        if v.p==0 and v.e==0:return
        self.data[i,j]=(self.data.get((i,j),Ball(0))+v).truncate(self.degree).rounded()
    def block(self,i,j,M,scale=1):
        for r in range(M.rows):
            for c in range(M.cols):
                if M[r,c]==0:continue
                if self.structural:self.add(i+r,j+c,scale*M[r,c])
                else:
                    # Preserve independently exact rational reciprocal blocks.
                    # Rounding these destroys Maxwell/material skew symmetry.
                    key=(i+r,j+c)
                    self.data[key]=self.data.get(key,Ball(0))+Ball(scale*M[r,c])
    def export(self):
        if self.structural:
            return S.MutableSparseMatrix(self.rows,self.cols,{k:S.expand(v) for k,v in self.data.items()}),S.S.Zero
        P=S.MutableSparseMatrix(self.rows,self.cols,{k:v.p for k,v in self.data.items() if v.p!=0})
        err=[S.Integer(0)]*self.rows
        for (i,j),v in self.data.items():err[i]+=v.e
        return P,max(err,default=S.Integer(0))

def construct(m,a,lo,hi,degree=8,gain=100,Wstar=100,structural=False,material_cells=None,edge_cells=None,include_global=True,static_global=True,drive_global=True):
    lo,hi,gain,Wstar=map(rat,(lo,hi,gain,Wstar));assert hi>lo and Wstar>0
    d=m['d'];M,N,C,B,H=d['M'],d['N'],d['C'],m['B'],m['H']
    T=d['T'];ts=T[:1,:];tr=T[8:15,:];high,low=a['rows']
    Ls,Ks=branch(S.Integer(2),S.Integer(1),-high['X'][:1,:1])
    Lr,Kr=branch(S.Integer(1),S.Integer(2),-low['X'][8:15,8:15])
    static_global=include_global and static_global
    drive_global=include_global and drive_global
    Mi=metric_inverse(M) if static_global else None
    Hi=metric_inverse(H)/2 if static_global or material_cells is None or material_cells else None
    Li=metric_inverse(Ls) if static_global or drive_global else None
    Lri=metric_inverse(Lr) if static_global else None
    n=len(a['models'])
    material_cells=set(range(n)) if material_cells is None else set(material_cells)
    edge_cells=set(a['order'][1:]) if edge_cells is None else set(edge_cells)
    assert all(0<=k<n for k in material_cells)
    assert all(k in a['order'][1:] for k in edge_cells)
    E=0;b=M.rows;z=b+N.rows;i=z+H.rows
    q,x,v=i+1,i+2,i+3;j=i+4;Q,X,V=j+7,j+14,j+21
    nc=j+28;size=nc+5*n+4
    e0,e1,h0,h1,p=[nc+k*n for k in range(5)]
    phi,mom,W,heat=range(size-4,size)
    A=Sparse(size,size,degree,structural);D1=Sparse(size,n,degree,structural);D2=Sparse(size,n,degree,structural);R=Sparse(n,size,degree,structural)
    if static_global:
      for row,col,mat in [(E,b,Mi*C.T*N),(E,z,-Mi*B),(E,i,Mi*ts.T),(E,j,-Mi*tr.T),(b,E,-C),(z,E,Hi*B.T),
                        (i,E,-Li*ts),(i,i,-Li),(i,q,-Li*Ks),(i,x,-Li),(j,E,Lri*tr),(j,j,-low['load']*Lri),(j,Q,-Lri*Kr),(j,X,-Lri)]:
        A.block(row,col,mat)
    if static_global:
      for row,col,dim,scale in [(q,i,1,1),(x,i,1,1),(x,v,1,-1),(v,x,1,1),(Q,j,7,1),(X,j,7,1),(X,V,7,-4),(V,X,7,1)]:
        A.block(row,col,S.eye(dim),scale)
    material_ids=sorted({idx for k in material_cells for idx in a['models'][k][0]})
    Z={} if not material_ids else {idx:S.symbols('material'+str(idx),real=True) for idx in material_ids} if structural else dict(zip(material_ids,wave({w:a['data'][w][0] for w in (1,2)},lo,hi,degree,indices=material_ids)))
    rr={}
    for k,(ids,r,c) in enumerate(a['models']):
        if k not in material_cells:continue
        if structural:
            inv,sp=S.symbols(f'inv{k} slope{k}',real=True)
        else:
            inv,sp=local_ratios(c,lo,hi,degree)
            inv,sp=inv.truncate(degree),sp.truncate(degree)
        rr[k]=[(e0+k,inv),(e1+k,inv),(h0+k,sp),(h1+k,-sp)]
        for col,val in rr[k]:R.add(k,col,val)
        if structural:
            f=S.symbols(f'force{k}_0:'+str(len(ids)),real=True)
            fp=S.symbols(f'forceprime{k}_0:'+str(len(ids)),real=True)
        else:
            f=wave(r,lo,hi,degree);fp=wave(r,lo,hi,degree,1)
        # Force derivative = f delta ratio + f' delta beat.
        for l,idx in enumerate(ids):
            for row in range(H.rows):
                scale=Hi[row,idx]
                if not scale:continue
                for col,val in rr[k]:A.add(z+row,col,scale*f[l]*val)
                A.add(z+row,h1+k,scale*fp[l]);A.add(z+row,h0+k,-scale*fp[l])
        zero=S.S.Zero if structural else Ball(0)
        power=sum((Z[idx]*f[l] for l,idx in enumerate(ids)),zero)
        pd=sum((Z[idx]*fp[l] for l,idx in enumerate(ids)),zero)
        for row in (e0+k,e1+k):
            for l,idx in enumerate(ids):A.add(row,z+idx,-f[l]*S.Rational(1,2))
            for col,val in rr[k]:A.add(row,col,-power*val*S.Rational(1,2))
            A.add(row,h1+k,-pd*S.Rational(1,2));A.add(row,h0+k,pd*S.Rational(1,2))
        for row,sgn in ((e0+k,1),(e1+k,-1)):
            A.add(row,e0+k,sp*sgn*S.Rational(1,2));A.add(row,e1+k,-sp*sgn*S.Rational(1,2))
        A.add(h1+k,p+k,1)
    # Instantaneous store exchange cancels exactly against delay replacement.
    # Retain only active directed current launch plus two delayed channels.
    for l in a['order'][1:]:
        if l not in edge_cells:continue
        k=a['parent'][l];f=a['flows'][l]
        if f==0:raise ValueError("zero-flow kink")
        src,dst,F=(k,l,f) if f>0 else (l,k,-f)
        if src not in rr:
            raise ValueError('directed-edge source must be present in material_cells')
        for row in (e0+src,e1+src):
            for col,val in rr[src]:A.add(row,col,-(F+gain)*val*S.Rational(1,2))
            D1.add(row,dst,-(F-gain)/2)
        for row in (e0+dst,e1+dst):
            D1.add(row,src,(F+gain)/2);D2.add(row,dst,(F-gain)/2)
        for row,sign in ((p+k,1),(p+l,-1)):
            A.add(row,h1+l,sign);A.add(row,h0+l,-sign)
            A.add(row,h1+k,-sign);A.add(row,h0+k,sign)
            A.add(row,p+l,S.Rational(sign,2));A.add(row,p+k,-S.Rational(sign,2))
    tau=[(h1,2),(h0,-2),(phi,-1),(p,1),(mom,-S.Rational(1,2))]
    if static_global:
        for col,val in tau:A.add(p,col,-2*val);A.add(mom,col,val)
        A.add(phi,mom,1)
    if drive_global and structural:
        drive,phase=S.symbols('drive phase',real=True)
    elif drive_global:
        co,si=local_trig(lo,hi,2,degree)
        drive=sqrt2()*co;phase=-sqrt2()*si
    if drive_global:
        A.add(i,phi,2*Li[0,0]*phase);A.add(i,W,Li[0,0]*drive*(1/Wstar))
        A.add(W,phi,-2*drive*phase);A.add(W,W,-drive*drive*(1/Wstar))
    return tuple(Y.export() for Y in (A,D1,D2,R))

def ratio_operator(m,a,lo,hi,degree=8):
    """Same ratio rows as construct, without assembling unrelated operators."""
    lo,hi=map(rat,(lo,hi))
    if hi<=lo:raise ValueError('positive ratio slab required')
    n=len(a['models'])
    nc=m['d']['M'].rows+m['d']['N'].rows+m['H'].rows+32
    R=Sparse(n,nc+5*n+4,degree)
    for k,(_,_,c) in enumerate(a['models']):
        inv,sp=local_ratios(c,lo,hi,degree)
        for j,v in ((nc+k,inv),(nc+n+k,inv),(nc+2*n+k,sp),(nc+3*n+k,-sp)):
            R.add(k,j,v.truncate(degree))
    return R.export()

def parity(m,a,delay,lo,hi,degree=8,certificate=None):
    """Numerical cross-owner diagnostic, not an exact derivative proof."""
    import numpy as np
    from solar_steelman_history_section import reduced
    mat,R,_,_,_=reduced(m,a,float(delay))
    bounds=construct(m,a,lo,hi,degree) if certificate is None else certificate
    worst=[]
    for u in (S.S.Zero,S.Rational(1,2),S.S.One):
        t=float(lo+(hi-lo)*u)
        for (P,e),actual in zip(bounds,(*mat(t),R(t))):
            approx=np.array(P.subs(s,u),dtype=float)
            diff=np.linalg.norm(approx-actual,np.inf)
            allowance=float(e)+1e-9*max(1,np.linalg.norm(actual,np.inf))
            if not np.isfinite(diff) or diff>allowance:
                raise ValueError(('coefficient parity',t,diff,allowance))
            worst.append(diff)
    return max(worst)

def fixture():
    lo,hi=S.Rational(0),S.Rational(1,10)
    x=Sparse(2,2,4);x.add(0,0,Ball(s, S.Rational(1,10)));x.add(0,1,2)
    P,e=x.export();assert P[0,0]==s and P[0,1]==2 and S.Rational(1,10)<=e<S.Rational(1,10)+S.Rational(1,2**64)
    c,z=local_trig(lo,hi,2,4)
    assert c.p.subs(s,0)==1 and z.p.subs(s,0)==0
    print('PASS sparse matrix enclosure fixture')
if __name__=='__main__':fixture()
