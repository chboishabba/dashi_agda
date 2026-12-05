"""Independent time jet of original finite captured stress, not continuum error.
Interval arithmetic on stored binary64 polynomial coefficients and fixed
quadrature/projector constants. No differentiation of prescribed R or source samples.
"""
import argparse,json,hashlib,math
from pathlib import Path
from functools import lru_cache
import numpy as np
import sympy as S
import mpmath as mp
iv=mp.iv;iv.dps=50

def scalar(x):return iv.mpf(float(x))
def arr(x):
    a=np.asarray(x);return np.array([scalar(v) for v in a.flat],object).reshape(a.shape)
def rat(x):return iv.mpf(int(x.p))/int(x.q)
def interval_bounds(x):
    return [math.nextafter(float(x.a),-math.inf),math.nextafter(float(x.b),math.inf)]
def seg(knots,t,side):return int(np.clip(np.searchsorted(knots,t,side=side)-1,0,len(knots)-2))

def spline_jet(knots,c,t,side):
    i=seg(knots,t,side);x=scalar(t)-scalar(knots[i]);a,b,d,e=arr(c[:,i])
    return ((a*x+b)*x+d)*x+e,(a*(3*x)+b*2)*x+d

def dense_jet(ts,F,y,t,side):
    i=seg(ts,t,side);dt=scalar(ts[i+1])-scalar(ts[i]);x=(scalar(t)-scalar(ts[i]))/dt
    a=arr(np.zeros_like(y[i]));b=a.copy()
    for j,f in enumerate(F[i][::-1]):
        a=a+arr(f);g=x if j%2==0 else 1-x;dg=1 if j%2==0 else -1
        b=b*g+a*dg;a=a*g
    return a+arr(y[i]),b/dt

class Radial:
    """Exact not-a-knot spline linear evaluation at fixed binary64 radii."""
    def __init__(self,knots):
        self.knots=tuple(map(float,knots));x=list(map(S.Rational,self.knots));m=len(x);assert m>=4
        self.x=x;h=[x[i+1]-x[i] for i in range(m-1)];A=S.zeros(m);B=S.zeros(m)
        A[0,0:3]=S.Matrix([[-h[1],h[0]+h[1],-h[0]]])
        A[-1,-3:]=S.Matrix([[-h[-1],h[-2]+h[-1],-h[-2]]])
        for i in range(1,m-1):
            l,r=h[i-1],h[i];A[i,i-1:i+2]=S.Matrix([[l,2*(l+r),r]])
            B[i,i-1:i+2]=S.Matrix([[6/l,-6/l-6/r,6/r]])
        self.M=A.inv()*B
    @lru_cache(maxsize=4096)
    def weights(self,r):
        i=seg(self.knots,r,'right');h=self.x[i+1]-self.x[i];u=(S.Rational(float(r))-self.x[i])/h;v=1-u
        e=S.zeros(1,len(self.x));e[0,i]=v;e[0,i+1]=u
        w=e+h*h*((v**3-v)*self.M[i,:]+(u**3-u)*self.M[i+1,:])/6
        return np.array([rat(q) for q in w],object)
    def eval(self,y,r):
        out=np.tensordot(self.weights(float(r)),y,axes=1);return out.item() if out.ndim==0 else out

def bump_jet(t):
    T=scalar(t);B=iv.sqrt(1+T*T);asinh=lambda x:iv.ln(x+iv.sqrt(1+x*x))
    if t==1.:return iv.mpf(0),iv.mpf(0)
    x=2*(asinh(T)-B/T-asinh(iv.mpf(1))+iv.sqrt(2))/scalar(.065)-1
    if x.b<=-1 or x.a>=1:return iv.mpf(0),iv.mpf(0)
    if not (x.a>-1 and x.b<1):raise ValueError('support seam needs separate interval subdivision')
    P=iv.exp(1-1/(1-x*x));Pt=P*(-2*x/(1-x*x)**2)*2*B/(T*T*scalar(.065))
    return P,Pt

def stress(t,H,Hd,G,Gd,P,Pd):
    w=1/(12*t**4);wd=-4*w/t;df=w*np.trace(H@G)/4;dd=(wd*np.trace(H@G)+w*np.trace(Hd@G+H@Gd))/4
    d=np.trace(H@P)/2;dt=np.trace(Hd@P+H@Pd)/2
    T=arr(np.zeros((4,4)));D=T.copy();I=arr(np.eye(3));T[0,0]=-df+d;D[0,0]=-dd+dt
    T[1:,1:]=I*(df/3+d)-H@P;D[1:,1:]=I*(dd/3+dt)-Hd@P-H@Pd
    return T,D

def complex_arr(x):
    a=np.asarray(x);return np.array([iv.mpc(scalar(complex(v).real),scalar(complex(v).imag)) for v in a.flat],object).reshape(a.shape)

def compatibility(t,k,T,Tt,C,R,Kknown,Gknown,cross):
    """Original W95 signed residual, with the independent interval T,Tt.
    Captured geometry and prescribed forcing are fixed rounded values here.
    """
    b=1/t;beta=iv.sqrt(1+b*b);D=np.diag([iv.mpf(1),t,t,t]);Di=np.diag([iv.mpf(1),b,b,b]);Dt=np.diag([0,1,1,1]);Dit=np.diag([0,-b*b,-b*b,-b*b]);Tc=Di@T@D
    Tct=Dit@T@D+Di@Tt@D+Di@T@Dt;T0=np.diag([-beta]+[-beta+b*b/(3*beta)]*3)
    G0=arr(np.zeros((4,4,4)))
    for i in range(1,4):G0[0,i,i]=t;G0[i,0,i]=G0[i,i,0]=b
    def cs(G,A):return np.array([sum(G[a,a,c]*A[c,j]-G[c,a,j]*A[a,c] for a in range(4) for c in range(4)) for j in range(4)],object)
    C,R,Kknown,Gknown,cross=map(complex_arr,(C,R,Kknown,Gknown,cross))
    ward=Tct[0]+Tc[3]*(iv.j*scalar(k))+cs(G0,Tc)+cs(Gknown,T0)+cross-D@R
    israel=C+D@Kknown@Di+T*3-arr(np.eye(4))*np.trace(T)
    return ward,israel

def enc_complex(a):
    return dict(real=np.array([interval_bounds(x.real) for x in a.flat]).reshape(a.shape+(2,)).tolist(),imag=np.array([interval_bounds(x.imag) for x in a.flat]).reshape(a.shape+(2,)).tolist())

def fixture():
    from scipy.interpolate import CubicSpline
    from scipy.integrate import solve_ivp
    x=np.array([0.,.25,1.,2.,3.]);f=lambda q:q**3-2*q*q+q+1;D=lambda q:3*q*q-4*q+1
    R=Radial(x);y=arr(f(x));checks=0
    for r in (.125,.5,1.5,2.75):
        lo,hi=interval_bounds(R.eval(y,r));assert lo<=f(r)<=hi;checks+=1
    sp=CubicSpline(x,f(x));v,d=spline_jet(x,sp.c,.5,'right');assert abs(float(v.mid)-f(.5))<1e-13 and abs(float(d.mid)-D(.5))<1e-13;checks+=1
    sol=solve_ivp(lambda t,y:np.array([2*t,3*t*t]),(0,1),[0,0],dense_output=True,method='DOP853',rtol=1e-12,atol=1e-14)
    F=np.array([q.F for q in sol.sol.interpolants]);Y=np.array([q.y_old for q in sol.sol.interpolants]);t=.37
    v,d=dense_jet(sol.sol.ts,F,Y,t,'left');assert max(abs(float(a.mid)-b) for a,b in zip(d,[2*t,3*t*t]))<1e-11;checks+=1
    # Nonzero product rule against exact symbolic derivative, not a Ward-derived jet.
    t=S.symbols('t',positive=True);m=S.diag(1,-1,0);q=S.diag(0,2,-2);h=t*t*m;g=t*q;p=t**3*q;w=1/(12*t**4);df=w*S.trace(h*g)/4;d=S.trace(h*p)/2;expected=S.diag(-df+d,0,0,0);expected[1:,1:]=(df/3+d)*S.eye(3)-h*p
    z=scalar(1.25);M=arr(np.array(m,float));Q=arr(np.array(q,float));a,b=stress(z,M*z**2,M*(2*z),Q*z,Q,Q*z**3,Q*(3*z**2))
    for i,j in np.ndindex((4,4)):
        want=S.diff(expected[i,j],t).subs(t,S.Rational(5,4));lo,hi=interval_bounds(b[i,j]);assert lo<=float(want)<=hi
    checks+=1
    zero=np.zeros((4,4));cross=np.array([1.,2.,3.,4.]);R=cross/np.array([1.,1.25,1.25,1.25]);T=arr(zero)
    W,J=compatibility(z,0,T,T,zero,R,zero,np.zeros((4,4,4)),cross)
    assert max(abs(float(v.real.mid)) for v in W)<1e-14
    W,J=compatibility(z,0,T,T,np.eye(4),R+np.array([1,0,0,0]),zero,np.zeros((4,4,4)),cross)
    assert interval_bounds(W[0].real)[1]<-.99 and interval_bounds(J[0,0].real)[0]>.99
    return checks+2

def replay(source,shared):
    import check_f8_original_retarded_all_sector as owner
    from check_f8_shared_history import digest
    from check_f8_full_band_wall_controller import triangles,sectors
    from check_f8_nonzero_convolution import project
    from check_f8_characteristic_history import coefficient
    owner.pins()
    with np.load(source,allow_pickle=False) as f:data={k:f[k] for k in f.files}
    with np.load(shared,allow_pickle=False) as f:history={k:f[k] for k in f.files if k not in ('spec','payload_sha256')};saved=str(f['payload_sha256']);spec=json.loads(str(f['spec']))
    cfg=json.loads(str(data['config']));assert str(data['identity'])==owner.identity(cfg)
    assert saved==digest(history)==cfg['shared_history_digest']
    capture={k:cfg[k] for k in ('K','cells','nh','nodes','end')};assert spec['config']==capture and spec['identity']==owner.identity(capture)
    ts=data['t'];ks=data['k'];assert len(ts)==cfg['source_times'] and data['T'].shape==(len(ts),len(ks),4,4) and np.isfinite(data['T']).all()
    rot=data['rotation'];Q=rot.T@np.diag([0.,1.,-1.])@rot;K=cfg['K'];nodes=cfg['nodes'];mu=scalar(cfg['muS']);rh=Radial(history['kh']);rc=Radial(history['kr']);rows=[]
    for i,t in enumerate(ts):
        P,Pd=bump_jet(float(t));tt=scalar(t)
        for side in ('left','right'):
            h,hd=spline_jet(history['clock'],history['h_c'],t,side)
            b,bd=dense_jet(history['ctrl_ts'],history['ctrl_F'],history['ctrl_y'],t,side);b=b.reshape(2,len(history['kr']),3)[0]/10**8;bd=bd.reshape(2,len(history['kr']),3)[0]/10**8
            def field(p):
                r=float(np.linalg.norm(p));E=arr(project(Q,p))*scalar(coefficient(np.array([r]))[0]);return E*rh.eval(h,r),E*rh.eval(hd,r),E*P,E*Pd
            for j,k in enumerate(ks):
                T=arr(np.zeros((4,4)));D=T.copy()
                for p,q,weight in triangles(k,K,K,nodes):
                    H,Hd,_,_=field(p);G,Gd,Pi,Pid=field(q);v,d=stress(tt,H,Hd,G,Gd,Pi,Pid);T+=v*scalar(weight);D+=d*scalar(weight)
                for p,q,weight in triangles(k,K,2*K,nodes):
                    r=float(np.linalg.norm(q))
                    if r:
                        e=arr(sectors(q/r,Q));charge=rc.eval(b,r)@e;cd=rc.eval(bd,r)@e;_,_,Pi,Pid=field(p);wt=scalar(weight);T[1:,1:]+=Pi*(charge*wt);D[1:,1:]+=(Pi*cd+Pid*charge)*wt
                if cfg['muS'] and 0<k<=K:
                    H,Hd,_,_=field(np.array([0.,0.,k]));T[1:,1:]-=H*mu;D[1:,1:]-=Hd*mu
                def enc(a):return np.array([interval_bounds(x) for x in a.flat]).reshape(a.shape+(2,)).tolist()
                mid=np.array([float(x.mid) for x in T.flat]).reshape(4,4);diff=float(np.max(abs(mid-data['T'][i,j])))
                W,J=compatibility(tt,k,T,D,*[data[name][i,j] for name in ('C','R','wall_extrinsic','wall_intrinsic_connection','wall_matter_cross')])
                rows.append(dict(t=float(t),k=float(k),side=side,T=enc(T),Tt=enc(D),ward=enc_complex(W),israel=enc_complex(J),rounded_packet_value_discrepancy=diff))
    return dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),shared_sha256=hashlib.sha256(shared.read_bytes()).hexdigest(),identity=str(data['identity']),rows=rows,scope='interval time jet of finite stored representation with fixed rounded spatial constants; no continuum or native solver error enclosure')

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--source',type=Path);p.add_argument('--shared',type=Path);a=p.parse_args()
    if (a.source is None)!=(a.shared is None):p.error('source and shared must be provided together')
    out=dict(controls=fixture(),actual=replay(a.source,a.shared) if a.source else None,source_admission=False,physical_admission=False)
    a.receipt.write_text(json.dumps(out,indent=2)+'\n');print('controls',out['controls'],'actual',out['actual'] is not None,flush=True)
if __name__=='__main__':main()
