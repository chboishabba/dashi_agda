"""Exact finite spline cell budgets for W106 subsidiary forcing.
No inference of original pair, native rounding or physical admission.
"""
import argparse,hashlib,json,math,copy
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import check_engineered_gravity_w99_bulk_interval as W
J,iv,num,SIG=W.J,W.iv,W.num,W.SIG


def rational(x):return F(float(x))
def interval(a,b):return iv.mpf([num(a).a,num(b).b])
def zeros(shape):return np.full(shape,J(),object)
def values(A):return np.array([a.v for a in A.flat],object).reshape(A.shape)
def lower(A):return np.array([a.t for a in A.flat],object).reshape(A.shape)
def bounds(A):return {s:np.array([W.bounds(getattr(x,s)) for x in A.flat]).reshape(A.shape+(2,)).tolist() for s in ('real','imag')}
def norm2(A):return sum((max(abs(x.real.a),abs(x.real.b))**2+max(abs(x.imag.a),abs(x.imag.b))**2 for x in A.flat),iv.mpf(0))
def upper(x):return W.bounds(x)[1]


def controls(sp,i):
    a,b=sp.x[i:i+2];h=b-a
    e=np.eye(len(sp.x),dtype=object);e=np.vectorize(F,otypes=[object])(e)
    return np.array([e[i],e[i]+h/3*np.array(sp.weights(a,1),object),e[i+1]-h/3*np.array(sp.weights(b,1),object),e[i+1]],object)

def split(B,axis):
    C=np.moveaxis(B,axis,0);left=[C[0]];right=[C[-1]]
    while len(C)>1:
        C=(C[:-1]+C[1:])*F(1,2);left.append(C[0]);right.append(C[-1])
    return np.moveaxis(np.array(left,object),0,axis),np.moveaxis(np.array(right[::-1],object),0,axis)

def restrict(B,axis,level,index):
    assert 0<=index<2**level
    for q in reversed(range(level)):B=split(B,axis)[(index>>q)&1]
    return B


def differentiate(B,axis,h,order):
    for _ in range(order):B=np.diff(B,axis=axis)*F(B.shape[axis]-1)/h
    return B


class Cell:
    # Form exact rational Bernstein coefficients on each axis, independently
    # of SciPy's rounded cubic coefficients. No large endpoint subtraction.
    def __init__(self,A,T,N,i,l,level=0,it=0,inn=0):
        A=np.asarray(A);assert A.shape[:2]==(len(T.x),len(N.x))
        self.shape=A.shape[2:];self.h=(T.h[i]/2**level,N.h[l]/2**level)
        Bt=restrict(controls(T,i),0,level,it);Bn=restrict(controls(N,l),0,level,inn)
        self.parts=[]
        for part in (A.real,A.imag):
            X=np.vectorize(rational,otypes=[object])(part).reshape(len(T.x),len(N.x),-1)
            B=np.array([Bt@X[:,:,j]@Bn.T for j in range(X.shape[-1])],object).transpose(1,2,0)
            self.parts.append(B)
    def __add__(self,other):
        assert self.shape==other.shape and self.h==other.h
        out=copy.copy(self);out.parts=[a+b for a,b in zip(self.parts,other.parts)];return out
    def __neg__(self):
        out=copy.copy(self);out.parts=[-a for a in self.parts];return out
    def at(self,dt=0,dn=0,edge=False,initial=False):
        ranges=[]
        for B in self.parts:
            D=differentiate(differentiate(B,0,self.h[0],dt),1,self.h[1],dn)
            if edge:D=D[:,:1]
            if initial:D=D[:1]
            ranges.append([interval(min(x),max(x)) for x in D.reshape(-1,D.shape[-1]).T])
        return np.array([iv.mpc(a,b) for a,b in zip(*ranges)],object).reshape(self.shape)
    def jet(self,dt=0,dn=0,edge=False):
        return np.array([J(v,t,n) for v,t,n in zip(self.at(dt,dn,edge).flat,self.at(dt+1,dn,edge).flat,self.at(dt,dn+1,edge).flat)],object).reshape(self.shape)


def geo(t,n):
    B=(1+t*t).sqrt();ch=(n.exp()+(-n).exp())/2;sh=(n.exp()-(-n).exp())/2
    a=t*ch-B*sh;c=B*ch-t*sh;N=c/B
    C=zeros((5,5,5));C[0,4,0]=C[0,0,4]=-a/c
    for j in range(1,4):C[j,0,j]=C[j,j,0]=1/a;C[j,4,j]=c/a;C[j,j,4]=-c/a
    return a,N,C


def gradient(t,k,n,V,Vt,Vn):
    a,N,C=geo(t,n);D=zeros((5,5));D[0]=Vt/N;D[3]=V*J(iv.j*k)/a;D[4]=Vn
    D-=np.array([c.T@V for c in C],object)
    return (D+D.T)/2


def bianchi(t,k,n,Q):
    a,N,C=geo(t,n);D=zeros((5,5,5));D[0]=np.array([J(x.t) for x in Q.flat],object).reshape(5,5)/N;D[4]=np.array([J(x.n) for x in Q.flat],object).reshape(5,5);D[3]=Q*J(iv.j*k)/a
    cov=[D[j]-C[j].T@Q-Q@C[j] for j in range(5)]
    return np.array([sum(SIG[j]*cov[j][j,b] for j in range(5))-sum(SIG[j]*D[b,j,j] for j in range(5))/2 for b in range(5)],object)


def wall(t,k,C,Ct,R,Qred,G):
    E=np.diag(SIG[:4]);A=(C+E@C.T@E)/2;At=(Ct+E@Ct.T@E)/2
    D=zeros((4,4,4));D[0]=At;D[3]=A*J(iv.j*k)/t
    G0=geo(t,J(0))[2][:4,:4,:4];cov=[D[j]+G0[j]@A-A@G0[j] for j in range(4)]
    f=np.array([3*R[b]+sum(cov[j][j,b] for j in range(4))-sum(D[b,j,j] for j in range(4)) for b in range(4)],object)
    return 2*(f+Qred[4,:4]+G[4,:4]),E@C-(E@C).T


def cell(data,T,N,i,j,l,level,it,inn):
    h=T.h[i]/2**level;d=N.h[l]/2**level;ta=T.x[i]+it*h;na=N.x[l]+inn*d
    t=J(interval(ta,ta+h),1,0);n=J(interval(na,na+d),0,1);k=num(float(data['k'][j]))
    def C(key):return Cell(data[key][:,j],T,N,i,l,level,it,inn)
    Q,Qr,S,V=map(C,('Q','Q_reduced','gauge_gradient','gauge_quadratic'))
    raw,red,decl=Q.jet(),Qr.jet(),S.jet();g=gradient(t,k,n,V.jet(),V.jet(1),V.jet(0,1))
    # Keep the actual stored reduced seam, not the producer identity.
    seam=(Qr+-Q+S).jet();contact=g-decl;physical=g+(Qr+-Q).jet()
    forcing=2*bianchi(t,k,n,red+g)
    out={key:bounds(values(x)) for key,x in [('seam',seam),('gauge_contact',contact),('physical_source_gap',physical),('total_forcing',forcing)]}
    budget={'forcing_l2_sq':upper(norm2(values(forcing))*num(h*d)),'physical_source_l2_sq':upper(norm2(values(physical))*num(h*d))}
    if i==0 and it==0:
        v=V.at(initial=True);vt=V.at(1,initial=True);q=Qr.at(initial=True);N0=geo(J(1),n)[1].v
        tr=sum(SIG[a]*q[a,a] for a in range(5));u0=v;u1=vt+np.array([2*N0*(q[0,b]+(tr/2 if b==0 else 0)) for b in range(5)],object)
        vn=V.at(0,1,initial=True);out.update(initial=bounds(u0),initial_t=bounds(u1),initial_n=bounds(vn))
        budget.update(initial_bulk_energy=upper(num(d)*(norm2(u1)/N0**2+norm2(vn)+(k*k/geo(J(1),n)[0].v**2+64)*norm2(u0))/2))
    if l==0 and inn==0:
        # Wall arrays are constant in n; evaluate on n=0, not the cell hull.
        def wallC(key):
            A=data[key][:,j];return Cell(np.repeat(A[:,None],len(N.x),axis=1),T,N,i,l,level,it,inn)
        Cc,R=wallC('C'),wallC('R');gw=gradient(t,k,J(0),V.jet(edge=True),V.jet(1,edge=True),V.jet(0,1,True))
        gR,sk=wall(t,k,Cc.jet(edge=True),Cc.jet(1,edge=True),R.jet(edge=True),Qr.jet(edge=True),gw)
        out.update(robin=bounds(values(gR)),robin_t=bounds(lower(gR)),skew=bounds(values(sk)))
        budget.update(robin_l2_sq=upper(norm2(values(gR))*num(h)),robin_t_l2_sq=upper(norm2(lower(gR))*num(h)),robin_sup_sq=upper(norm2(values(gR))))
        if i==0 and it==0:
            u=V.at(edge=True,initial=True);C0=Cc.at(edge=True,initial=True);E=np.diag(SIG[:4]);dn=E@C0+C0.T@E
            corner=np.r_[dn.ravel(),sum(SIG[b]*dn[b,b] for b in range(4))-2*u[4]]
            out['initial_wall_normal_demand']=bounds(corner)
            budget['initial_wall_energy_upper']=upper(num(F(3,2))*(norm2(u[:4])+norm2(values(gR))))
    return dict(index=[i,j,l,it,inn],level=level,lanes=out,budget=budget)


def fixtures():
    from scipy.interpolate import CubicSpline
    from check_engineered_gravity_w106_subsidiary_source import row,Lift,wall_data
    ts=np.array([1.,1.0125,1.025,1.05]);ns=np.array([0.,.03125,.0625,.125]);T,N=W.Spline(ts),W.Spline(ns)
    rng=np.random.default_rng(108);data={'k':np.array([3.])}
    for name,shape in [('Q',(5,5)),('Q_reduced',(5,5)),('gauge_gradient',(5,5)),('gauge_quadratic',(5,)),('C',(4,4)),('R',(4,))]:
        v=rng.normal(size=shape)+1j*rng.normal(size=shape)
        if name in ('Q','Q_reduced','gauge_gradient'):v=(v+v.T)/2
        if name in ('C','R'):data[name]=np.array([(t-1)**2*v for t in ts])[:,None]
        else:data[name]=np.array([[((t-1)**2+n**3+(t-1)*n)*v for n in ns] for t in ts])[:,None]
    def check(lane,x):
        for s in ('real','imag'):
            a=np.asarray(lane[s]);y=getattr(x,s);assert np.all(a[...,0]-1e-11<=y) and np.all(y<=a[...,1]+1e-11),(s,y,a)
    ntest=0
    for level in (0,1):
        r=cell(data,T,N,0,0,0,level,0,0);Q,Qr,S,V=[Lift(ts,ns,data[key][:,0]) for key in ('Q','Q_reduced','gauge_gradient','gauge_quadratic')];C,R=[CubicSpline(ts,data[key][:,0]) for key in ('C','R')]
        for t in np.linspace(ts[0],ts[0]+(ts[1]-ts[0])/2**level,4):
            for n in np.linspace(ns[0],ns[1]/2**level,4):
                a=row(t,3.,n,Q,S,V);q=Qr.at(t,n);seam=q-a['raw']+a['declared'];check(r['lanes']['seam'],seam);check(r['lanes']['physical_source_gap'],seam+a['contact']);check(r['lanes']['gauge_contact'],a['contact'])
                from check_engineered_gravity_w106_subsidiary_source import divtrace
                total=a['total_forcing']+2*divtrace(t,3.,n,q,Qr.at(t,n,1),Qr.at(t,n,0,1))-a['linear_forcing'];check(r['lanes']['total_forcing'],total);ntest+=1
                if n==0:
                    def rob(tt):
                        b=row(tt,3.,0,Q,S,V);f,g=wall_data(tt,3.,C(tt),C(tt,1),R(tt),Qr.at(tt,0),b['V'],b['Vt']);beta=np.sqrt(1+tt**-2);return g+b['Vn'][:4]-np.diag([-1/beta,-beta,-beta,-beta])@b['V'][:4]
                    check(r['lanes']['robin'],rob(t));eps=1e-6;check(r['lanes']['robin_t'],(rob(t+eps)-rob(t-eps))/(2*eps))
    # Independent exact rational Bernstein hull of a nonmonotone cubic,
    # verifies interior extrema are not lost by sampling endpoints.
    z=np.array([[float(-(t-1.01875)**2+.001) for n in ns] for t in ts]);A=Cell(z,T,N,1,0);a=A.at().item().real;assert a.b>max(z[1,0],z[2,0])
    zero=Cell(data['Q'][:,0],T,N,0,0);assert all(x==0 for b in (zero+-zero).parts for x in b.flat)
    # Signed Robin energy correction and coercivity algebra.
    import sympy as s
    u,ut,g,gt=s.symbols('u ut g gt');assert s.expand(-ut*g+(ut*g+u*gt+2*g*gt)-(u*gt+2*g*gt))==0
    coarse=cell(data,T,N,0,0,0,0,0,0)['budget'];fine=assemble([cell(data,T,N,0,0,0,1,i,j)['budget'] for i in range(2) for j in range(2)])
    assert all(fine[k]<=coarse[k]+1e-15 for k in fine), (coarse,fine)
    return dict(sample_comparisons=ntest,interior_bernstein=True,robin_cancellation=True,coarse_budget=coarse,refined_budget=fine)


def assemble(budgets):
    # All terms positive bounds on squared norms. Sum exact binary64 rationals
    # once and round outward; the Robin supremum is a max, NOT a sum.
    out={}
    for k in set().union(*(b.keys() for b in budgets)):
        xs=[b[k] for b in budgets if k in b];assert all(math.isfinite(x) and x>=0 for x in xs)
        out[k]=max(xs) if k=='robin_sup_sq' else math.nextafter(float(sum(map(F,xs))),math.inf)
    return out


def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--source',type=Path);p.add_argument('--index',type=int,default=0);p.add_argument('--level',type=int,default=0);a=p.parse_args();assert 0<=a.level<=8
    if a.source is None:out=dict(controls=fixtures(),actual=None)
    else:
        import check_f8_original_retarded_all_sector as owner
        from check_engineered_gravity_w106_subsidiary_source import blob
        assert blob(Path(owner.__file__))=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins();pin=sha(a.source)
        with np.load(a.source,allow_pickle=False) as f:data={k:f[k] for k in f.files}
        cfg=json.loads(str(data['config']));assert str(data['identity'])==owner.identity(cfg)
        shape0=(len(data['t']),len(data['k']),len(data['n']));assert len(data['t'])==cfg['source_times'] and len(data['n'])==cfg['normal_cells']+1 and len(data['k'])>0 and np.isfinite(data['k']).all()
        for key,shape in [('Q',shape0+(5,5)),('Q_reduced',shape0+(5,5)),('gauge_gradient',shape0+(5,5)),('gauge_quadratic',shape0+(5,)),('C',shape0[:2]+(4,4)),('R',shape0[:2]+(4,))]:assert data[key].shape==shape and np.isfinite(data[key]).all(),key
        T,N=W.Spline(data['t']),W.Spline(data['n']);assert T.x[0]==1 and T.x[-1]<=F(float(1.05)) and N.x[0]==0 and N.x[-1]==F(1,8)
        shape=(len(T.x)-1,len(data['k']),len(N.x)-1,2**a.level,2**a.level);idx=np.unravel_index(a.index,shape);i,j,l,it,inn=map(int,idx)
        out=dict(controls=None,actual=dict(source_sha256=pin,identity=str(data['identity']),flat_index=a.index,total=int(np.prod(shape)),**cell(data,T,N,i,j,l,a.level,it,inn)));assert sha(a.source)==pin
    out.update(source_admission=False,physical_admission=False,scope='exact rational not-a-knot tensor spline of rounded packet samples; directed interval cell enclosure, not actual original pair interpolation or native error');tmp=a.receipt.with_suffix('.tmp');tmp.write_text(json.dumps(out,indent=2)+'\n');tmp.replace(a.receipt);print(json.dumps(out['controls'] or out['actual']['budget']),flush=True)
if __name__=='__main__':main()
