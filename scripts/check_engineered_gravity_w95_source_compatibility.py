"""W95 source-side Ward/Israel receiver and subsidiary residual algebra.
A source packet is optional; manufactured controls are not physical source acceptance.
"""
import argparse,hashlib,json
from pathlib import Path
import numpy as np
import sympy as s
from scipy.interpolate import CubicSpline


def exact():
    # Original FRW material source factors: Wlin_0=-K clock_res,
    # Wlin_i=-t*w fluid_res, where acceleration source is R0/K,Ri/w.
    t,K,w=s.symbols('t K w',positive=True);R=s.Matrix(s.symbols('R:4'));a=s.Matrix(s.symbols('a:4'))
    M=s.diag(K,t*w,t*w,t*w);P=s.diag(1,t,t,t);F=s.diag(1/K,1/w,1/w,1/w)
    assert M*F==P
    assert (-M*(a+F*R)+M*a+P*R).applyfunc(s.expand)==s.zeros(4,1)
    # Exact Israel trace reverse in dimension four, arbitrary mixed tensors.
    T=s.Matrix(4,4,lambda i,j:s.Symbol(f'T{i}{j}'));J=s.Matrix(4,4,lambda i,j:s.Symbol(f'J{i}{j}'));I=s.eye(4)
    K0=-3*T+s.trace(T)*I;K1=K0+J
    assert s.expand(s.trace(K0)-s.trace(T))==0
    assert s.expand(s.trace(K0)**2-s.trace(K0*K0)-3*s.trace(T)**2+9*s.trace(T*T))==0
    assert s.expand(s.trace(K1)**2-s.trace(K1*K1)-s.trace(K0)**2+s.trace(K0*K0)-2*s.trace(K0)*s.trace(J)+2*s.trace(K0*J)-s.trace(J)**2+s.trace(J*J))==0
    # Covariant divergence of trace reverse, arbitrary tangential connection.
    conn=[s.Matrix(4,4,lambda i,j:s.Symbol(f'G{a}{i}{j}')) for a in range(4)]
    deriv=[s.Matrix(4,4,lambda i,j:s.Symbol(f'D{a}{i}{j}')) for a in range(4)]
    def div(A,d):return s.Matrix([sum(d[i][i,j]+sum(conn[i][i,c]*A[c,j]-conn[i][c,j]*A[i,c] for c in range(4)) for i in range(4)) for j in range(4)])
    assert (div(K0,[-3*D+s.trace(D)*I for D in deriv])-s.Matrix([s.trace(D) for D in deriv])+3*div(T,deriv)).applyfunc(s.expand)==s.zeros(4,1)
    # Normal gauge forcing: trace reverse of reduced Ricci plus sym gradient.
    Snn,Stra,dnn,dtan,G=s.symbols('Snn Stra dnn dtan G');Enn=Snn-Stra/2+(dnn-dtan)/2
    assert s.expand(2*Enn+G-(dnn-dtan+2*Snn-Stra+G))==0
    return 6


def connection_stress(G,T):return np.einsum('aac,cb->b',G,T)-np.einsum('cab,ac->b',G,T)

def source_defects(t,k,T,Tt,C,R,Kknown,Gknown,cross):
    # T,Tt in reference orthonormal mixed frame. Known geometry is coordinate mixed.
    D=np.diag([1.,t,t,t]);Di=np.diag([1.,1/t,1/t,1/t]);Dt=np.diag([0.,1.,1.,1.]);Dit=np.diag([0.,-1/t**2,-1/t**2,-1/t**2])
    Tc=Di@T@D;Tct=Dit@T@D+Di@Tt@D+Di@T@Dt
    b=1/t;beta=np.sqrt(1+b*b);rho=beta-1;p=-rho+b*b/(3*beta);T0=np.diag([-rho-1]+[p-1]*3)
    G0=np.zeros((4,4,4));
    for i in range(1,4):G0[0,i,i]=t;G0[i,0,i]=G0[i,i,0]=b
    W=Tct[0]+1j*k*Tc[3]+connection_stress(G0,Tc)+connection_stress(Gknown,T0)+cross
    ward=W-np.array([1,t,t,t])*R
    # For h_n imposed via effective C, true independent geometry must satisfy Israel.
    israel=C+D@Kknown@Di+3*T-np.trace(T)*np.eye(4)
    return ward,israel


def fixture():
    # Manufactured nonzero data exercise signs and independently perturb R,C.
    t=1.2;k=3.;T=np.arange(16).reshape(4,4)*.01;Tt=T*.2;K=np.eye(4)*.3;G=np.zeros((4,4,4));cross=np.array([.1,-.2,.3,-.4]);D=np.diag([1,t,t,t]);Di=np.linalg.inv(D)
    W,J=source_defects(t,k,T,Tt,np.zeros((4,4)),np.zeros(4),K,G,cross)
    C=-J;R=W/np.array([1,t,t,t]);w,j=source_defects(t,k,T,Tt,C,R,K,G,cross)
    assert np.max(abs(w))<1e-14 and np.max(abs(j))<1e-14
    w,j=source_defects(t,k,T,Tt,C+np.eye(4),R+np.array([1,0,0,0]),K,G,cross)
    np.testing.assert_allclose(w,[-1,0,0,0],atol=1e-14);np.testing.assert_allclose(j,np.eye(4),atol=1e-14)
    return 'nonzero compatible source and independent Ward/Israel negative controls'


def consume(path):
    # Exact source identity and owner pins; not a manufactured substitute.
    import check_f8_original_retarded_all_sector as owner
    owner.pins()
    with np.load(path,allow_pickle=False) as f:data={k:f[k] for k in f.files}
    assert str(data['identity'])==owner.identity(json.loads(str(data['config'])))
    t=data['t'];k=data['k'];n=data['n'];assert len(t)>=4 and np.all(np.diff(t)>0) and n[0]==0
    required=('T','C','R','wall_extrinsic','wall_intrinsic_connection','wall_matter_cross','Q','Q_reduced','gauge_gradient','gauge_quadratic')
    for name in required:assert data[name].shape[:2]==(len(t),len(k)) and np.isfinite(data[name]).all(),name
    # Differentiate the captured T, never compute its derivative from prescribed R.
    Tt=CubicSpline(t,data['T'],axis=0)(t,1);ward=[];israel=[]
    for i,tt in enumerate(t):
        w=[];j=[]
        for l,kk in enumerate(k):
            a,b=source_defects(tt,kk,data['T'][i,l],Tt[i,l],data['C'][i,l],data['R'][i,l],data['wall_extrinsic'][i,l],data['wall_intrinsic_connection'][i,l],data['wall_matter_cross'][i,l]);w.append(a);j.append(b)
        ward.append(w);israel.append(j)
    ward=np.asarray(ward);israel=np.asarray(israel);seam=data['Q_reduced']-data['Q']+data['gauge_gradient']
    # Bulk Bianchi source residual uses independent jets of raw Ricci source.
    assert len(n)>=4 and np.all(np.diff(n)>0)
    qt=CubicSpline(t,data['Q'],axis=0)(t,1);qn=CubicSpline(n,data['Q'],axis=2)(n,1)
    bianchi=np.array([[[owner.divtrace(tt,kk,nn,data['Q'][i,j,l],qt[i,j,l],qn[i,j,l]) for l,nn in enumerate(n)] for j,kk in enumerate(k)] for i,tt in enumerate(t)])
    def enc(a):return {'real':a.real.tolist(),'imag':a.imag.tolist()}
    return dict(source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),identity=str(data['identity']),t=t.tolist(),k=k.tolist(),ward=enc(ward),israel=enc(israel),ward_max=float(np.max(abs(ward))),israel_max=float(np.max(abs(israel))),reduced_source_seam_max=float(np.max(abs(seam))),raw_bianchi=enc(bianchi),raw_bianchi_max=float(np.max(abs(bianchi))),scope='independent spline-jet diagnostic; no interval derivative or forced IBVP certificate')


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--source',type=Path);a=p.parse_args()
    out=dict(exact_checks=exact(),manufactured=fixture(),actual_source=consume(a.source) if a.source else None,source_admission=False,actual_native_evolution=False,physical_admission=False)
    a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2),flush=True)
if __name__=='__main__':main()
