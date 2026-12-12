"""Finite represented original F8 bulk source jets with directed interval arithmetic.
Fixed rounded spatial quadrature/projectors; not integration or continuum error.
Each immutable source/history replay receipt covers one explicit clock/mode/normal row.
"""
import argparse,hashlib,json,math
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import mpmath as mp
import numpy as np
iv=mp.iv;iv.dps=40


def num(x):
    if isinstance(x,F):return iv.mpf(x.numerator)/x.denominator
    if isinstance(x,(complex,np.complexfloating)):return iv.mpc(float(x.real),float(x.imag))
    if isinstance(x,(float,np.floating,int,np.integer)):return iv.mpf(float(x)) if not isinstance(x,(int,np.integer)) else iv.mpf(int(x))
    return x


class J:
    """Value, independent t and n derivatives; immutable interval arithmetic."""
    __slots__=('v','t','n')
    def __init__(self,v=0,t=0,n=0):self.v,self.t,self.n=map(num,(v,t,n))
    @staticmethod
    def cast(x):return x if isinstance(x,J) else J(x)
    def __add__(a,b):
        b=J.cast(b);return J(a.v+b.v,a.t+b.t,a.n+b.n)
    __radd__=__add__
    def __neg__(a):return J(-a.v,-a.t,-a.n)
    def __sub__(a,b):return a+-J.cast(b)
    def __rsub__(a,b):return J.cast(b)+-a
    def __mul__(a,b):
        b=J.cast(b);return J(a.v*b.v,a.t*b.v+a.v*b.t,a.n*b.v+a.v*b.n)
    __rmul__=__mul__
    def inv(a):
        v=1/a.v;return J(v,-a.t*v*v,-a.n*v*v)
    def __truediv__(a,b):return a*J.cast(b).inv()
    def __rtruediv__(a,b):return J.cast(b)*a.inv()
    def __pow__(a,n):
        assert isinstance(n,int) and n>=0
        r=J(1)
        for _ in range(n):r=r*a
        return r
    def sqrt(a):
        v=iv.sqrt(a.v);return J(v,a.t/(2*v),a.n/(2*v))
    def exp(a):
        v=iv.exp(a.v);return J(v,v*a.t,v*a.n)


class Spline:
    """Exact not-a-knot interpolation weights via rational tridiagonal adjoint.
    m0,m_last eliminated; O(N) rational elimination per query, no dense inverse.
    """
    def __init__(self,x):
        self.x=tuple(F(float(v)) for v in x);assert len(self.x)>=4
        h=[b-a for a,b in zip(self.x,self.x[1:])];assert min(h)>0;self.h=h
        N=len(h)-1;d=[2*(h[i]+h[i+1]) for i in range(N)];lo=h[1:-1].copy();up=lo.copy()
        d[0]+=h[0]*(h[0]+h[1])/h[1];up[0]-=h[0]**2/h[1]
        d[-1]+=h[-1]*(h[-2]+h[-1])/h[-2];lo[-1]-=h[-1]**2/h[-2]
        # Factor transpose (off-diagonals reversed).
        self.up=lo;self.d=d;self.mul=[]
        for i in range(1,N):
            q=up[i-1]/d[i-1];self.mul.append(q);d[i]-=q*lo[i-1]
        assert all(v!=0 for v in d)
    @lru_cache(maxsize=512)
    def weights(self,x,order):
        x=F(float(x));N=len(self.x);assert self.x[0]<=x<=self.x[-1] and order in (0,1,2)
        i=min(N-2,bisect_right(self.x,x)-1);h=self.h[i];u=(x-self.x[i])/h;v=1-u
        a=[F(0)]*N;b=a.copy()
        if order==0:a[i],a[i+1]=v,u;b[i],b[i+1]=h*h*(v**3-v)/6,h*h*(u**3-u)/6
        elif order==1:a[i],a[i+1]=-1/h,1/h;b[i],b[i+1]=h*(1-3*v*v)/6,h*(3*u*u-1)/6
        else:b[i],b[i+1]=v,u
        h=self.h;c=b[1:-1];c[0]+=b[0]*(h[0]+h[1])/h[1];c[1]-=b[0]*h[0]/h[1];c[-1]+=b[-1]*(h[-2]+h[-1])/h[-2];c[-2]-=b[-1]*h[-1]/h[-2]
        for j,q in enumerate(self.mul,1):c[j]-=q*c[j-1]
        for j in range(len(c)-1,-1,-1):c[j]=(c[j]-(self.up[j]*c[j+1] if j<len(c)-1 else 0))/self.d[j]
        for j,q in enumerate(c,1):
            l,r=h[j-1:j+1];a[j-1]+=6*q/l;a[j]-=6*q*(1/l+1/r);a[j+1]+=6*q/r
        return tuple(a)
    def apply(self,y,x,order=0):
        return sum((v*num(q) for v,q in zip(y,self.weights(x,order)) if q),iv.mpf(0))


def time_normal(ts,ns,states,t,n):
    # Exact tensor product on captured binary64 samples. Original rebuilds
    # the time and normal not-a-knot splines; no fitting to Q or use of Ward.
    T=Spline(ts);N=Spline(ns);shape=states.shape[1:3];out=np.empty((2,3)+shape,object)
    for i,j in np.ndindex(shape):
        for dt in (0,1):
            v=[T.apply([num(x) for x in states[:,i,j,l]],t,dt) for l in range(len(ns))]
            for dn in (0,1,2):out[dt,dn,i,j]=N.apply(v,n,dn)
    X=[]
    for j in range(shape[1]):
        X.append([J(out[0,d,i,j],out[1,d,i,j],out[0,d+1,i,j]) for i,d in ((0,0),(1,0),(2,0),(1,1),(2,1))])
    return X


def geometry(t,n,k,X):
    t,n=J(t,1,0),J(n,0,1);B=(1+t*t).sqrt();ch=(n.exp()+(-n).exp())/2;sh=(n.exp()-(-n).exp())/2
    a=t*ch-B*sh;c=B*ch-t*sh;N=c/B;Nn=-a/B;Nt=a/B**2-c*t/B**3
    H,R,L,Rn,Ln=X;W=(R+L)/2;V=(R-L)/2;Wn=(Rn+Ln)/2;Vn=(Rn-Ln)/2
    Wt=N*Vn+(Nn-3*N*c/a)*V-3*N*W/a-N*num(k)**2*H/a**2
    ht=N*W;hn=V;htt=Nt*W+N*Wt;htn=Nn*W+N*Wn;hnn=Vn
    z=1/a;b=(1+z*z).sqrt();d=B*z/b;e=b/z
    g=[H,B*ht+hn,d*ht+e*hn,B*B*htt+2*B*htn+hnn+t*ht,B*d*htt+(B*e+d)*htn+e*hnn+t*z/b*ht,d*d*htt+2*d*e*htn+e*e*hnn+(t*(z/b)**2+B/b**3)*ht-hn/(z*z*b)]
    frame=np.full((5,5),J(),object)
    for i in range(5):frame[i,i]=z
    frame[0,0]=frame[4,4]=z*b;frame[0,4]=frame[4,0]=-z*z
    return g,z,frame


def jets(k,A,g):
    f,ft,fz,ftt,ftz,fzz=g;ik=[J(complex(0,float(v))) for v in k];a=np.full((5,5),J(),object)
    for i,j in np.ndindex((3,3)):a[i+1,j+1]=J(float(A[i,j]))
    d=[ft,*[v*f for v in ik],fz];dd=np.full((5,5),J(),object);dd[0,0]=ftt;dd[0,4]=dd[4,0]=ftz;dd[4,4]=fzz
    for i in range(3):
        dd[0,i+1]=dd[i+1,0]=ik[i]*ft;dd[4,i+1]=dd[i+1,4]=ik[i]*fz
        for j in range(3):dd[i+1,j+1]=ik[i]*ik[j]*f
    return a*f,np.array([a*v for v in d],object),np.array([[a*dd[i,j] for j in range(5)] for i in range(5)],object)


SIG=(-1,1,1,1,1)
def conn(d):
    return np.array([[[SIG[a]*(d[b,a,c]+d[c,a,b]-d[a,b,c])/2 for c in range(5)] for b in range(5)] for a in range(5)],object)


def ordered(p,q,z):
    # Literal indexed contractions of pinned full_pair_source. All three
    # lanes propagated together; no interval-unsupported numpy.einsum.
    H,dh,_=p;_,dg,ddg=q;C=conn(dh);D=conn(dg);dD=[conn(x) for x in ddg]
    def dc(m,a,b,c):return -SIG[a]*sum((dh[m,a,l]*D[l,b,c]+H[a,l]*dD[m][l,b,c] for l in range(5)),J())
    tr=sum((H[a,b]*dg[4,b,a] for a,b in np.ndindex((5,5))),J())/(2*z)
    R=np.empty((5,5),object)
    for i,j in np.ndindex((5,5)):
        R[i,j]=sum((dc(a,a,i,j)-dc(j,a,i,a) for a in range(5)),J())+sum((C[a,a,l]*D[l,i,j]-C[a,j,l]*D[l,i,a] for a,l in np.ndindex((5,5))),J())-(SIG[i]*tr if i==j else J())
    return R


def pair_sum(t,n,kh,X,table):
    gs=[]
    for k,x in zip(kh,X):g,z,frame=geometry(t,n,k,x);gs.append(g)
    ip=Spline(kh);cache={}
    def at(r):
        r=float(r)
        if r not in cache:
            w=ip.weights(r,0);cache[r]=[sum((g[i]*num(q) for g,q in zip(gs,w) if q),J()) for i in range(6)]
        return cache[r]
    raw=np.full((5,5),J(),object);swap=raw.copy()
    for p,q,w,rp,rq,A,G in table:
        P,Q=jets(p,A,at(rp)),jets(q,G,at(rq));raw+=ordered(P,Q,z)*J(float(w));swap+=ordered(Q,P,z)*J(float(w))
    B=(raw+swap+raw.T+swap.T)/4
    return frame.T@B@frame


def bianchi(t,n,k,Q):
    # Original divtrace contraction in the background normal-parallel frame.
    t,n=num(t),num(n);B=iv.sqrt(1+t*t);ch=(iv.exp(n)+iv.exp(-n))/2;sh=(iv.exp(n)-iv.exp(-n))/2
    a=t*ch-B*sh;c=B*ch-t*sh;N=c/B;h=1/a;kn=-c/a;k0=-a/c
    C=np.full((5,5,5),num(0),object);C[0,4,0]=C[0,0,4]=k0
    for j in range(1,4):C[j,0,j]=C[j,j,0]=h;C[j,4,j]=-kn;C[j,j,4]=kn
    v=np.array([x.v for x in Q.flat],object).reshape(5,5);D=np.full((5,5,5),num(0),object)
    for i,j in np.ndindex((5,5)):
        D[0,i,j]=Q[i,j].t/N;D[3,i,j]=iv.j*num(k)*v[i,j]/a;D[4,i,j]=Q[i,j].n
    cov=[D[j]-C[j].T@v-v@C[j] for j in range(5)]
    return [sum(SIG[a]*cov[a][a,b] for a in range(5))-sum(SIG[a]*D[b,a,a] for a in range(5))/2 for b in range(5)]


def bounds(x):
    a,b=float(x.a),float(x.b);assert math.isfinite(a) and math.isfinite(b)
    return [math.nextafter(a,-math.inf),math.nextafter(b,math.inf)]
def enc(a):
    return {lane:{part:np.array([bounds(getattr(getattr(v,lane),part)) for v in a.flat]).reshape(a.shape+(2,)).tolist() for part in ('real','imag')} for lane in ('v','t','n')}


def controls():
    # Nonuniform knots; every value/first/second derivative of a cubic exact.
    x=[0,.125,.5,1.,2.];sp=Spline(x);f=lambda t:t**3-2*t*t+t+1
    for t in (.125,.25,.75,2.):
        for d,y in enumerate((f(t),3*t*t-4*t+1,6*t-4)):
            lo,hi=bounds(sp.apply([num(f(v)) for v in x],t,d));assert lo<=y<=hi
    # Time/normal tensor product and independent derivatives (mixed included).
    ts=np.array([1.,1.25,1.5,2.]);ns=np.array([0.,.25,.5,1.]);states=np.empty((4,3,4,4))
    for i,t in enumerate(ts):
        for j,n in enumerate(ns):states[i,:,:,j]=t*t*n*n
    X=time_normal(ts,ns,states,1.25,.25)[0]
    for a,w in zip((X[0].v,X[0].t,X[0].n,X[3].v,X[3].t,X[3].n),(25/256,5/32,25/32,25/32,5/4,25/8)):
        lo,hi=bounds(a);assert lo<=w<=hi,(lo,w,hi)
    # Independent diagonal time-only TT Ricci expansion at f=T²,
    # R00=f f''+(f')²/2, R11=R22=-(f')²/2. n lane rescales f.
    A=np.diag([1.,-1.,0.]);g=[J(1,2,1),J(2,2,2),J(),J(2,0,2),J(),J()];P=jets([0,0,0],A,g);out=ordered(P,P,J(2,1,1))
    for i,j in np.ndindex((5,5)):
        v=4 if (i,j)==(0,0) else -2 if i==j and i in (1,2) else 0
        for lane,w in zip(('v','t','n'),(v,2*v,2*v)):
            a=getattr(out[i,j],lane);lo,hi=bounds(a.real);assert lo<=w<=hi,(i,j,lane,lo,w,hi);lo,hi=bounds(a.imag);assert lo<=0<=hi
    # Explicit conformal term, with constant first jet and second z-linear.
    P=jets([0,0,0],A,[J(1),J(),J(),J(),J(),J()]);Q=jets([0,0,0],A,[J(2),J(),J(1),J(),J(),J()]);out=ordered(P,Q,J(2,1,2))
    for i in range(5):
        for lane,w in zip(('v','t','n'),(-SIG[i]/2,SIG[i]/4,SIG[i]/2)):
            lo,hi=bounds(getattr(out[i,i],lane).real);assert lo<=w<=hi
    # Frame geometry and derivatives at a rational wall point.
    _,z,M=geometry(1.,0.,0.,[J()]*5);E=np.diag(SIG);G=M.T@E@M
    for i,j in np.ndindex((5,5)):
        for lane in ('v','t','n'):
            a=getattr(G[i,j]-z*z*int(E[i,j]),lane);lo,hi=bounds(a);assert lo<=0<=hi
    # Full nonzero signed pair/frame path and zero-source Bianchi receiver.
    X=[[J(.1,.2,.3),J(.2,.3,.4),J(.3,.4,.5),J(.1,.1,.1),J(.2,.2,.2)] for _ in range(4)]
    p=np.array([1.,0.,0.]);q=np.array([0.,2.,0.]);A=np.diag([0,1,-1]);G=np.diag([1,0,-1]);out=pair_sum(1.,0.,[0.,1.,2.,3.],X,[(p,q,1.,1.,2.,A,G)])
    assert bounds(out[0,0].v.real)[1]<0;assert all(bounds(v.real)[0]<=0<=bounds(v.real)[1] for v in bianchi(1.,0.,1.,np.full((5,5),J(),object)))
    enc(out);return 6


def replay(source,shared,index):
    import check_f8_original_retarded_all_sector as owner
    from check_f8_shared_history import digest
    owner.pins()
    with np.load(source,allow_pickle=False) as f:data={k:f[k] for k in f.files}
    with np.load(shared,allow_pickle=False) as f:h={k:f[k] for k in f.files if k not in ('spec','payload_sha256')};saved=str(f['payload_sha256']);spec=json.loads(str(f['spec']))
    cfg=json.loads(str(data['config']));assert str(data['identity'])==owner.identity(cfg);assert saved==digest(h)==cfg['shared_history_digest']
    capture={k:cfg[k] for k in ('K','cells','nh','nodes','end')};assert spec['config']==capture and spec['identity']==owner.identity(capture)
    ts,ks,ns=data['t'],data['k'],data['n'];assert data['Q'].shape==(len(ts),len(ks),len(ns),5,5) and len(ts)==cfg['source_times'] and len(ns)==cfg['normal_cells']+1
    i,j,l=np.unravel_index(index,(len(ts),len(ks),len(ns)));t,k,n=map(float,(ts[i],ks[j],ns[l]));rot=data['rotation'];assert np.array_equal(rot,np.array(cfg['rotation']))
    X=time_normal(h['clock'],np.linspace(0,.5,h['states'].shape[-1]),h['states'],t,n);Q=rot.T@np.diag([0.,1.,-1.])@rot;table=owner.kernel_tables(cfg['K'],k,cfg['nodes'],Q)
    out=pair_sum(t,n,h['kh'],X,table);mid=np.array([complex(float(v.v.real.mid),float(v.v.imag.mid)) for v in out.flat]).reshape(5,5)
    return dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),shared_sha256=hashlib.sha256(shared.read_bytes()).hexdigest(),identity=str(data['identity']),index=index,total=len(ts)*len(ks)*len(ns),t=t,k=k,n=n,pairs=len(table),jets=enc(out),raw_bianchi=[dict(real=bounds(v.real),imag=bounds(v.imag)) for v in bianchi(t,n,k,out)],packet_midpoint_discrepancy=float(np.max(abs(mid-data['Q'][i,j,l]))))


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--source',type=Path);p.add_argument('--shared',type=Path);p.add_argument('--index',type=int);a=p.parse_args()
    if (a.source is None)!=(a.shared is None) or (a.source is None)!=(a.index is None):p.error('source, shared and index together')
    out=dict(controls=controls(),actual=replay(a.source,a.shared,a.index) if a.source else None,scope='point enclosure of exact finite spline representation and fixed rounded pair constants; no native roundoff, quadrature, integration or continuum enclosure',source_admission=False,physical_admission=False)
    tmp=a.receipt.with_suffix('.tmp');tmp.write_text(json.dumps(out,indent=2)+'\n');tmp.replace(a.receipt);print('controls',out['controls'],'actual',out['actual'] is not None,flush=True)
if __name__=='__main__':main()
