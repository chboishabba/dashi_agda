"""Source-only subsidiary forcing, original wall seam and independent spline lift.
Finite source diagnostics, not a physical admission or continuum enclosure.
"""
import argparse, hashlib, json
from pathlib import Path
import numpy as np
from scipy.interpolate import CubicSpline
import sympy as S

E=np.diag([-1.,1.,1.,1.,1.]);E4=E[:4,:4];sig=np.diag(E)

def geo(t,n):
    B=np.sqrt(1+t*t);a=t*np.cosh(n)-B*np.sinh(n);c=B*np.cosh(n)-t*np.sinh(n)
    N=c/B;Nt=a/B**2-c*t/B**3;Nn=-a/B
    return a,c,N,Nt,Nn,B

def connections(t,n):
    a,c,N,Nt,Nn,B=geo(t,n)
    def make(h,kn,k0):
        C=np.zeros((5,5,5));C[0,4,0]=C[0,0,4]=k0
        for j in range(1,4):
            C[j,0,j]=C[j,j,0]=h;C[j,4,j]=-kn;C[j,j,4]=kn
        return C
    return (make(1/a,-c/a,-a/c),make(-N/a**2,1/(B*a*a),-1/(B*c*c)),make(c/a**2,-1/a**2,1/c**2))

def divtrace(t,k,n,Q,Qt,Qn):
    a,c,N,*_=geo(t,n);C,_,_=connections(t,n)
    d=np.zeros((5,5,5),complex);d[0]=Qt/N;d[3]=1j*k/a*Q;d[4]=Qn
    cov=np.array([d[j]-C[j].T@Q-Q@C[j] for j in range(5)])
    return np.einsum('a,aab->b',sig,cov)-np.einsum('ab,cba->c',E,d)/2

def gauge_jet(t,k,n,V,Vt,Vn,Vtt,Vtn,Vnn):
    a,c,N,Nt,Nn,_=geo(t,n);C,Ct,Cn=connections(t,n)
    def frame(x,xt,xn):
        d=np.zeros((5,5),complex);d[0]=xt/N;d[3]=1j*k/a*x;d[4]=xn
        return d
    D=frame(V,Vt,Vn)-np.array([Cj.T@V for Cj in C])
    Dt=frame(Vt,Vtt,Vtn)-np.array([Cj.T@Vt+Cjt.T@V for Cj,Cjt in zip(C,Ct)])
    Dn=frame(Vn,Vtn,Vnn)-np.array([Cj.T@Vn+Cjn.T@V for Cj,Cjn in zip(C,Cn)])
    Dt[0]-=Nt/N**2*Vt;Dt[3]-=1j*k*N/a**2*V
    Dn[0]-=Nn/N**2*Vt;Dn[3]+=1j*k*c/a**2*V
    grad=(D+D.T)/2;gt=(Dt+Dt.T)/2;gn=(Dn+Dn.T)/2
    # Independent covector wave: covariant derivative of the two-index D.
    ed=[Dt/N,np.zeros_like(D),np.zeros_like(D),1j*k/a*D,Dn]
    wave=sum(sig[j]*(ed[j]-C[j].T@D-D@C[j])[j] for j in range(5))-4*V
    return grad,gt,gn,wave

def effective(C): return (C+E4@C.T@E4)/2

def wall_div(t,k,C,Ct):
    # Mixed-tensor covariant divergence in the fixed reference wall frame.
    G=connections(t,0)[0][:4,:4,:4];d=np.zeros((4,4,4),complex);d[0]=Ct;d[3]=1j*k/t*C
    cov=np.array([d[j]+G[j]@C-C@G[j] for j in range(4)])
    return np.einsum('aab->b',cov)-np.trace(d,axis1=1,axis2=2)

def wall_data(t,k,C,Ct,R,Qred,V,Vt):
    A=effective(C);At=effective(Ct);f=3*R+wall_div(t,k,A,At)
    dVn=np.array([Vt[4],0,0,1j*k/t*V[4]])
    return f,2*(f+Qred[4,:4])+dVn

def initial(t,n,Qred,V,Vt):
    N=geo(t,n)[2];c_t=2*N*(Qred-E*np.trace(E@Qred)/2)[0]
    return V,Vt+c_t

class Lift:
    """Explicit tensor-product normal cubic lift of runtime time splines.
    This comparison is NOT the discrete normal solver or original W99 spline.
    """
    def __init__(self,t,n,A): self.n=n;self.time=CubicSpline(t,A,axis=0)
    def at(self,t,n,dt=0,dn=0): return CubicSpline(self.n,self.time(t,dt),axis=0)(n,dn)

def row(t,k,n,Q,G,V):
    q,qt,qn=[Q.at(t,n,*ij) for ij in ((0,0),(1,0),(0,1))]
    g,gt,gn=[G.at(t,n,*ij) for ij in ((0,0),(1,0),(0,1))]
    v,vt,vn,vtt,vtn,vnn=[V.at(t,n,*ij) for ij in ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))]
    d,dt,dn,w=gauge_jet(t,k,n,v,vt,vn,vtt,vtn,vnn)
    raw=divtrace(t,k,n,q,qt,qn);red=divtrace(t,k,n,q-g,qt-gt,qn-gn)
    contact=d-g;bc=divtrace(t,k,n,contact,dt-gt,dn-gn)
    # Wave C_total = 2 B(Qred) + wave(V). Equivalent to raw + contact.
    total=2*red+w;check=total-2*(raw+bc)
    return dict(raw=q,declared=g,V=v,Vt=vt,Vn=vn,contact=contact,linear_forcing=2*red,total_forcing=total,raw_bianchi=raw,contact_bianchi=bc,identity_defect=check)

def maxabs(x): return float(np.max(np.abs(x)))
def enc(a):return dict(real=np.asarray(a).real.tolist(),imag=np.asarray(a).imag.tolist())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def blob(p):
    b=Path(p).read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

def consume(path,w105=None):
    import check_f8_original_retarded_all_sector as owner
    assert blob(Path(owner.__file__))=='02de72db39ea27abb598d0f586399f9d1ce3e839'
    owner.pins();pin=sha(path)
    with np.load(path,allow_pickle=False) as f:d={k:f[k] for k in f.files}
    cfg=json.loads(str(d['config']));assert str(d['identity'])==owner.identity(cfg)
    ts,ks,ns=d['t'],d['k'],d['n'];assert len(ts)>=4 and len(ns)>=4 and ns[0]==0 and np.all(np.diff(ts)>0) and np.all(np.diff(ns)>0)
    shape=(len(ts),len(ks),len(ns));assert len(ts)==cfg['source_times'] and len(ns)==cfg['normal_cells']+1
    for name,sh in [('Q',shape+(5,5)),('Q_reduced',shape+(5,5)),('gauge_gradient',shape+(5,5)),('gauge_quadratic',shape+(5,)),('C',shape[:2]+(4,4)),('R',shape[:2]+(4,))]:assert d[name].shape==sh and np.isfinite(d[name]).all(),name
    rows=[]
    if w105 is not None:
        ledger=json.loads((w105/'ledger.json').read_text());wp=ledger['pin']
        assert ledger['status']=='finite_point_coverage_complete' and not ledger['source_admission']
        assert wp['source_sha256']==pin and wp['identity']==str(d['identity']) and wp['shape']==list(shape)
        assert ledger['done']==list(range(int(np.prod(shape))))
    def mid(x):
        a=np.asarray(x['real']);b=np.asarray(x['imag']);return a[...,0]/2+a[...,1]/2+1j*(b[...,0]/2+b[...,1]/2)
    for j,k in enumerate(ks):
        Q,G,V=[Lift(ts,ns,d[name][:,j]) for name in ('Q','gauge_gradient','gauge_quadratic')]
        Red=Lift(ts,ns,d['Q_reduced'][:,j]);C,R=[CubicSpline(ts,d[name][:,j],axis=0) for name in ('C','R')]
        for i,t in enumerate(ts):
            for l,n in enumerate(ns):
                a=row(t,k,n,Q,G,V);qred=Red.at(t,n);seam=qred-a['raw']+a['declared']
                # Runtime packet's own reduced source is independently retained.
                b=2*divtrace(t,k,n,qred,Red.at(t,n,1),Red.at(t,n,0,1));a['packet_reduced_seam']=seam;a['packet_linear_forcing']=b;a['packet_total_forcing']=a['total_forcing']+b-a['linear_forcing']
                if n==0:
                    f,robin=wall_data(t,k,C(t),C(t,1),R(t),qred,a['V'],a['Vt']);beta=np.sqrt(1+t**-2);K=np.diag([-1/beta,-beta,-beta,-beta])
                    total=robin+a['Vn'][:4]-K@a['V'][:4]
                    a.update(codazzi_linear=f,linear_inner_robin=robin,total_inner_robin=total,wall_skew=E4@C(t)-(E4@C(t)).T,linear_inner_normal=-a['V'][4])
                    a['robin_identity_defect']=total-2*(f+a['raw'][4,:4]+a['contact'][4,:4]+seam[4,:4])
                if n==ns[-1]:a['linear_outer_dirichlet']=-a['V']
                if t==ts[0]:
                    g,gt=initial(t,n,qred,a['V'],a['Vt']);a.update(zero_state_initial_total=g,zero_state_initial_total_t=gt)
                    if n==0:
                        dn=2*E4@effective(C(t));a['zero_state_wall_normal_demand']=np.r_[dn.ravel(),np.trace(E4@dn)-2*a['V'][4]]
                if w105 is not None:
                    ix=int(np.ravel_multi_index((i,j,l),shape));p=w105/('row-%06d'%ix)/'complete.json';r=json.loads(p.read_text())
                    assert r['source_sha256']==pin and r['identity']==str(d['identity']) and r['index']==ix and not r['source_admission'] and not r['physical_admission']
                    assert all(r[key]==wp[key] for key in ('shared_sha256','checker_sha256','row_total'))
                    assert (r['t'],r['k'],r['n'])==(float(t),float(k),float(n))
                    b=r['lanes'];a['runtime_minus_W105_raw_bianchi']=a['raw_bianchi']-mid(b['raw_bianchi']);a['runtime_minus_W105_gauge_contact']=a['contact']-mid(b['gauge_contact']);a['runtime_minus_W105_reduced_bianchi']=a['packet_linear_forcing']/2-mid(b['reduced_bianchi'])
                rows.append(dict(t=float(t),k=float(k),n=float(n),**{key:enc(v) for key,v in a.items()}))
    assert pin==sha(path)
    return dict(source_sha256=pin,identity=str(d['identity']),rows=rows,scope='point diagnostics of explicit tensor-product cubic lift of runtime packet; not W105 original representation, discrete normal solver or interval enclosure',source_admission=False,physical_admission=False)

def exact():
    # Algebra of skew removal, trace reverse initial jet, signed forcing.
    e=S.diag(-1,1,1,1);C=S.Matrix(4,4,lambda i,j:S.Symbol(f'C{i}{j}'));K=S.diag(*S.symbols('K:4'));h=S.Matrix(4,4,lambda i,j:S.Symbol(f'h{min(i,j)}{max(i,j)}'));z=S.Symbol('z')
    D=2*e*C+h*K-K*h+z*e*K;sk=(D-D.T)/2;assert (e*((D-sk)-h*K+K*h-z*e*K)/2-(C+e*C.T*e)/2+e*(h*K-K*h)/2).applyfunc(S.expand)==S.zeros(4) # general C alone; commutator skew separately below
    # In actual owner the material skew cancels the commutator; C contributes only this skew.
    assert (2*e*((C+e*C.T*e)/2)-(2*e*C+(2*e*C).T)/2).applyfunc(S.expand)==S.zeros(4)
    r,s,g=S.symbols('r s g');assert S.expand(2*(r-s)+2*g-2*(r+(g-s)))==0
    return 3

def owner_fixture(path):
    raw=Path(path).read_bytes();assert hashlib.sha256(raw).hexdigest()=='a9247815595e7de537d573db171934d8b16dbf0e44816c9f8962921ca6f6e16b'
    env=dict(np=np,E=E,I4=np.eye(4));exec(compile(raw,str(path),'exec'),env);return env['material'],env['boundary']

def fixtures(owner=None):
    rng=np.random.default_rng(106);worst=0.;margins=[]
    for t in (1.,1.025,1.05):
        for k in (0.,32.,4096.):
            for n in (0.,.067,.125):
                v,vt,vn,vtt,vtn,vnn=rng.normal(size=(6,5))+1j*rng.normal(size=(6,5));g,gt,gn,w=gauge_jet(t,k,n,v,vt,vn,vtt,vtn,vnn)
                b=2*divtrace(t,k,n,g,gt,gn);worst=max(worst,maxabs(w-b));np.testing.assert_allclose(w,b,atol=5e-8,rtol=2e-12)
    # Deliberately incorrect declared gradient: exact signed defect survives.
    t,k,n=1.025,3.,.06;v=np.array([1,2,3,4,5],complex);g,gt,gn,w=gauge_jet(t,k,n,v,v*2,v*3,v*4,v*5,v*6)
    assert maxabs(w)>0;assert maxabs(g)>0
    ts=np.linspace(1,1.05,5);ns=np.linspace(0,.125,5)
    V=Lift(ts,ns,np.array([[(tt**2+nn**3)*v for nn in ns] for tt in ts]))
    Q=Lift(ts,ns,np.array([[(tt+nn**2)*E for nn in ns] for tt in ts]));G=Lift(ts,ns,np.array([[(tt*nn)*E for nn in ns] for tt in ts]))
    a=row(t,k,n,Q,G,V);np.testing.assert_allclose(a['identity_defect'],0,atol=1e-10);assert maxabs(a['contact'])>0
    C=rng.normal(size=(4,4));Ct=rng.normal(size=(4,4));R=rng.normal(size=4);a=row(t,k,0,Q,G,V);f,robin=wall_data(t,k,C,Ct,R,a['raw']-a['declared'],a['V'],a['Vt']);beta=np.sqrt(1+t**-2);K0=np.diag([-1/beta,-beta,-beta,-beta])
    np.testing.assert_allclose(robin+a['Vn'][:4]-K0@a['V'][:4],2*(f+a['raw'][4,:4]+a['contact'][4,:4]),atol=1e-10)
    assert maxabs(robin)>0
    if owner:
        material,boundary=owner
        for t in (1.,1.025,1.05):
            for k in (0.,3.,32.):
                p=rng.normal(size=(5,5))+1j*rng.normal(size=(5,5));p=(p+p.T)/2;p[:4,4]=p[4,:4]=0
                pt=rng.normal(size=(5,5));pt=(pt+pt.T)/2;pt[:4,4]=pt[4,:4]=0
                m,mv,R=rng.normal(size=(3,4));C,Ct=rng.normal(size=(2,4,4));dn,acc,T,sk=boundary(t,k,p,pt,m,mv,C,R)
                beta=np.sqrt(1+t**-2);K0=np.diag([-1/beta,-beta,-beta,-beta]);h=p[:4,:4];zz=p[4,4]
                got=E4@(dn[:4,:4]-h@K0+K0@h-zz*E4@K0)/2
                np.testing.assert_allclose(got,-3*T+np.trace(T)*np.eye(4)+effective(C),atol=2e-12)
                np.testing.assert_allclose(sk[:4,:4],E4@C-(E4@C).T,atol=2e-12)
                # Independent linear induced coordinate connection and Codazzi:
                # derivative from original owner at +/- local polynomial jet.
                def state(dt):
                    tt=t+dt;pp=p+dt*pt;mm=m+dt*mv+dt*dt*acc/2;vv=mv+dt*acc;cc=C+dt*Ct
                    dd,_,_,_=boundary(tt,k,pp,pt,mm,vv,cc,R);B=np.sqrt(1+tt**-2);K=np.diag([-1/B,-B,-B,-B]);hh=pp[:4,:4]
                    A=E4@(dd[:4,:4]-hh@K+K@hh-pp[4,4]*E4@K)/2;D=np.diag([1,tt,tt,tt]);return np.linalg.solve(D,A@D)
                eps=1e-5;A=state(0);At=(state(-2*eps)-8*state(-eps)+8*state(eps)-state(2*eps))/(12*eps)
                D=np.diag([1,t,t,t]);Di=np.linalg.inv(D);Dt=np.diag([0,1,1,1]);g0=D@E4@D;gi=np.linalg.inv(g0);dh=np.zeros((4,4,4),complex);dh[0]=Dt@h@D+D@pt[:4,:4]@D+D@h@Dt;dh[3]=1j*k*D@h@D;dg=np.zeros_like(dh);dg[0]=Dt@E4@D+D@E4@Dt;hc=D@h@D
                def gamma(inv,d):return np.einsum('al,lbc->abc',inv,(d.transpose(1,0,2)+d.transpose(1,2,0)-d)/2)
                G0=gamma(gi,dg);G1=gamma(gi,dh)+gamma(-gi@hc@gi,dg)
                def cs(G,A):return np.einsum('aac,cb->b',G,A)-np.einsum('cab,ac->b',G,A)
                cod=Di@(At[0]+1j*k*A[3]+cs(G0,A)+cs(G1,K0)-np.array([np.trace(At),0,0,1j*k*np.trace(A)]))
                pred=3*R+wall_div(t,k,effective(C),effective(Ct));np.testing.assert_allclose(cod,pred,atol=3e-8,rtol=2e-8);margins.append(maxabs(cod-pred))
    return dict(wave_fixtures=27,wave_max_abs_discrepancy=worst,owner_wall_fixtures=len(margins),owner_codazzi_max_abs_discrepancy=max(margins,default=None))

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--source',type=Path);p.add_argument('--owner-slice',type=Path);p.add_argument('--w105-work',type=Path);a=p.parse_args()
    if a.w105_work and not a.source:p.error('--w105-work requires --source')
    owner=owner_fixture(a.owner_slice) if a.owner_slice else None
    out=dict(exact=exact(),fixtures=fixtures(owner),actual=consume(a.source,a.w105_work) if a.source else None,source_admission=False,physical_admission=False)
    a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2),flush=True)
if __name__=='__main__':main()
