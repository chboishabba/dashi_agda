"""W93: literal F8 frozen-time full normal transfer and independent wall defects.
Numerical branch locator only; no variable-time, continuum or physical certification.
"""
import argparse, hashlib, json
from pathlib import Path
import numpy as np
from scipy.linalg import expm, qr, svd
from scipy.optimize import root
import check_f8_original_retarded_all_sector as owner
import check_f8_gn_tensor_transfer as donor

I=np.eye(15); Z=np.zeros((15,15)); MIX=np.array([i for i,(a,b) in enumerate(owner.IDS) if a<4 and b==4]); NEU=np.setdiff1d(np.arange(15),MIX)


def blob(text):
    b=text.encode();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()


def pins(allow_extracted):
    a=Path(owner.__file__).read_text(); b=Path(donor.__file__).read_text()
    import re
    extracted=blob(a)=='db089ae2f3cc6a55b75a191f563925b6b5e07977'
    if extracted:
        assert allow_extracted;frag=a
    else:
        assert blob(a)=='02de72db39ea27abb598d0f586399f9d1ce3e839'
        frag='import numpy as np\nimport sympy as s\n'+''.join(re.search(r'^'+name+r' = .*$',a,re.M)[0]+'\n' for name in ('IDS','E','I4'))+a[a.index('def geo('):a.index('def bulk_jets(')]+a[a.index('def pack('):a.index('def tidal(')]
    assert blob(frag)=='db089ae2f3cc6a55b75a191f563925b6b5e07977'
    if blob(b)=='b209d5eca0c1db7a9b868ca2789e221e54a6b55a':
        assert allow_extracted;extracted=True
    else:
        assert blob(b)=='1cb4a0b01be328202bd3178960663c96f5c20d57';b=b[:b.index('\ndef norm(')]
    assert blob(b)=='b209d5eca0c1db7a9b868ca2789e221e54a6b55a'
    return {'owner_slice':blob(frag),'donor_slice':blob(b),'extracted_local_sources':extracted}


class Collar:
    def __init__(self,t,k,n,coeff):
        self.t=t;self.k=k;self.n=n;self.scale=max(1.,k/t);self.d=.125;self.dx=self.d/n
        self.rows=[]
        for x in (np.arange(n)+.5)*self.dx:
            a,c,N,Nn,Nt=owner.geo(t,x);Bt,_,_,B3,V=coeff(t,x)
            self.rows.append((a,c,N,Nn,Nt,Bt,B3,V))

    def normal(self,z,row):
        a,c,N,Nn,Nt,Bt,B3,V=row;s=self.scale
        B=((z*z+Nt*z/N+N*N*self.k**2/a**2)*I-z*Bt-1j*self.k/self.t*B3-V)/(N*N)
        return np.block([[Z,s*I],[B/s,(3*c/a-Nn/N)*I]])

    def frame(self,z):
        N=owner.geo(self.t,self.d)[2]
        Q=qr(np.vstack([I,-z/(N*self.scale)*I]),mode='economic')[0]
        for row in reversed(self.rows):
            Q=qr(expm(-self.dx*self.normal(z,row))@Q,mode='economic')[0]
        return Q

    def wall(self,z,Q):
        t,k,s=self.t,self.k,self.scale; A=np.empty((19,19),complex)
        for j in range(19):
            y=Q[:,j] if j<15 else np.zeros(30,complex)
            p=owner.unpack(y[:15]);pn=owner.unpack(s*y[15:]);m=np.eye(4,dtype=complex)[:,j-15] if j>=15 else np.zeros(4,complex)
            g,acc,_,_=owner.boundary(t,k,p,z*p,m,z*m,np.zeros((4,4)),np.zeros(4))
            A[:,j]=np.r_[owner.pack(p)[MIX],owner.pack(pn-g)[NEU]/s,(z*z*m-acc)/s**2]
        return A

    def schur(self,z):
        Q=self.frame(z);A=self.wall(z,Q);B=A[:15,:15];C=A[:15,15:]
        X=np.linalg.solve(B,C);S=A[15:,15:]-A[15:,:15]@X
        defect=np.linalg.norm(B@X-C,2)
        return Q,A,S,float(np.linalg.cond(B)),float(defect)

    def diagnostic(self,z):
        Q,A,S,cond,defect=self.schur(z);_,sv,Vh=svd(A);x=Vh[-1].conj();y=Q@x[:15];m=x[15:];s=self.scale
        p=owner.unpack(y[:15]);pn=owner.unpack(s*y[15:]);g,acc,T,skew=owner.boundary(self.t,self.k,p,z*p,m,z*m,np.zeros((4,4)),np.zeros(4))
        gauge=owner.divtrace(self.t,self.k,0.,p,z*p,pn)
        G=np.zeros((5,19),complex)
        for j in range(15):
            u=owner.unpack(Q[:15,j]);un=owner.unpack(s*Q[15:,j]);G[:,j]=owner.divtrace(self.t,self.k,0.,u,z*u,un)/s
        aug=float(svd(np.vstack([A,G]),compute_uv=False)[-1])
        return {'augmented_sigma_min':aug,'z':[float(z.real),float(z.imag)],'sigma_min':float(sv[-1]),'sigma_schur':float(svd(S,compute_uv=False)[-1]),'metric_condition':cond,'inverse_defect':defect,'harmonic_wall_over_scale':float(np.linalg.norm(gauge)/s),'unsymmetrized_wall_over_scale':float(np.linalg.norm(skew)/s),'metric_fraction':float(np.linalg.norm(y)),'material_fraction':float(np.linalg.norm(m))}


def branches(t,k):
    b=1/t; w=b**4/12;K=b*b/(3*np.sqrt(1+b*b))-w; a=k/t
    c=sorted(x.real for x in np.roots([1,8*K,0,-2*K*a*a]) if abs(x.imag)<1e-8 and x.real>0)
    f=sorted(x.real for x in np.roots([1,-6*w,-2*a*a/3,2*w*a*a]) if abs(x.imag)<1e-8 and x.real>0)
    return [(name,1j*np.sqrt(a*a-lam*lam)) for name,lam in zip(('clock','fluid_small','fluid_large','transverse'),c+f+[6*w])]


def seek(C,z):
    def fun(x):
        S=C.schur(complex(*x))[2]; d=np.linalg.det(S);return [d.real,d.imag]
    # Determinant contains a transverse double root. Convergence is diagnostic only.
    r=root(fun,[z.real,z.imag],options={'maxfev':40,'xtol':1e-9});q=complex(*r.x)
    return q,bool(r.success),int(r.nfev)


def adm_bracket():
    import sympy as S
    x,p=S.symbols('x p',real=True); H=S.Function('H')(x,p)
    N=S.Function('N')(x); M=S.Function('M')(x)
    pb=lambda a,b:S.diff(a,x)*S.diff(b,p)-S.diff(a,p)*S.diff(b,x)
    assert S.simplify(pb(N*H,M*H)-H*S.diff(H,p)*(M*S.diff(N,x)-N*S.diff(M,x)))==0
    m=S.Function('m')(x); h=S.Function('h')(x); e=S.sqrt(m*m+h*p*p)
    assert S.simplify(e*S.diff(e,p)-h*p)==0
    # Scalar spatial gradient bracket after integrating against compact lapse tests.
    q=S.Function('q')(x);pi=S.Function('pi')(x);V=S.Function('V')
    a=lambda n:-S.diff(n*h*S.diff(q,x),x)+n*S.diff(V(q),q)
    assert S.simplify(a(N)*M*pi-N*pi*a(M)-h*pi*S.diff(q,x)*(N*S.diff(M,x)-M*S.diff(N,x)))==0
    # All local matter-field variations with no lapse derivative cancel.
    L=S.Function('L')(x);assert S.expand(N*L*M*pi-M*L*N*pi)==0
    return 4


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--allow-extracted',action='store_true');a=p.parse_args();src=pins(a.allow_extracted);coeff=owner.coefficients();out=[]
    # Manufactured principal-only constant normal equation: exact outer basis
    # for z=k=0 is span (I,0); scaling and QR must preserve it.
    Q=qr(np.vstack([I,Z]),mode='economic')[0];M=np.block([[Z,I],[Z,Z]])
    assert np.linalg.norm(expm(-.125*M)@Q-Q)<1e-14
    for t,k in ((1.,32.),(1.,128.),(1.2,128.)):
        low=Collar(t,k,24,coeff);high=Collar(t,k,48,coeff);fine=Collar(t,k,96,coeff)
        for name,z0 in branches(t,k):
            seed=z0+.1;z,ok,nfev=seek(low,seed)
            # Root-refinement in the same actual full frozen normal model.
            zh,okh,nfevh=seek(high,z)
            zf,okf,nfevf=seek(fine,zh);d=fine.diagnostic(zf);coarse=low.diagnostic(z);atseed=high.diagnostic(seed)
            Q0=low.frame(zh);Q1=high.frame(zh);sub=float(np.linalg.norm(Q0@Q0.conj().T-Q1@Q1.conj().T,2))
            row={'t':t,'k_comoving':k,'branch_seed':name,'principal_seed_imag':float(z0.imag),'seed':atseed,'coarse':coarse,'refined':d,'root_shift_24_48':float(abs(zh-z)),'root_shift_48_96':float(abs(zf-zh)),'subspace_difference':sub,'solver_success':[ok,okh,okf],'evaluations':[nfev,nfevh,nfevf]}
            assert np.isfinite([sub,d['sigma_min'],d['inverse_defect'],d['harmonic_wall_over_scale']]).all()
            out.append(row);print(t,k,name,d['z'],d['sigma_min'],d['harmonic_wall_over_scale'],flush=True)
    rec={'source_slices':src,'normal_panels':[24,48,96],'collar':.125,'rows':out,'actual_native_evolution':False,'constraint_compatible_roots_certified':False,'variable_time_estimate':False,'physical_admission':False}
    # Retain all branch outcomes and signed residuals; avoid redundant root vectors.
    fields=('sigma_min','sigma_schur','augmented_sigma_min','metric_condition','inverse_defect','harmonic_wall_over_scale','unsymmetrized_wall_over_scale','metric_fraction','material_fraction')
    short=lambda v:float(format(v,'.10g'))
    rec['adm_symbolic_checks']=adm_bracket();rec['diagnostic_columns']=['Re z','Im z',*fields]
    for row in out:
        for key in ('seed','coarse','refined'):
            d=row[key];row[key]=[short(x) for x in [*d['z'],*(d[f] for f in fields)]]
        for key in ('principal_seed_imag','root_shift_24_48','root_shift_48_96','subspace_difference'):row[key]=short(row[key])
    a.receipt.write_text(json.dumps(rec,separators=(',',':'))+'\n')

if __name__=='__main__':main()
