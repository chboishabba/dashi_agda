"""Frozen original transverse normal graph and joint harmonic residual.
Numerical diagnostics, not interval root enclosure or time-dependent stability.
"""
import argparse,json,types
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root
from check_engineered_gravity_w106_retarded_w97 import Evolution,pack,unpack,free,V,ii,jj
from check_engineered_gravity_w106_subsidiary_source import blob,maxabs


def fixture(owner,t=1.025,ks=(128.,512.,2048.,8192.)):
    fun=owner.coefficients();o=types.SimpleNamespace(boundary=owner.boundary,geo=owner.geo,divtrace=owner.divtrace,coefficients=lambda:fun)
    ids=[list(zip(ii,jj)).index(x) for x in ((0,1),(1,3),(1,4))];d=.125;beta=np.sqrt(1+t**-2);w=t**-4/12;K=t**-2/(3*beta)-w;b=1/t
    z0=(1+1j*np.sqrt(3))/(2*t);hlimit=-6*w*t*(z0-b)*(z0+3*b);rows=[]
    Z=np.zeros((5,5),complex);I=np.eye(3);P=np.eye(15)[:,ids]
    def expand(x):return unpack(P@x)
    for k in ks:
        ev=Evolution(o,k,np.linspace(0,d,3),lambda t:None);N=o.geo(t,d)[2]
        def response(z,rtol=2e-9):
            G=np.column_stack([ev.inv@np.r_[-free(z*expand(x)/N),-V.T@o.divtrace(t,k,d,expand(x),z*expand(x),Z)] for x in I])
            assert maxabs(np.delete(G,ids,axis=0))<1e-8
            def rhs(y,M):
                n=y/k;a,c,N,Nn,_=o.geo(t,n);Bt,B1,B2,B3,U=fun(t,n);B=((z*z+N*N*k*k/a**2)*np.eye(15)-z*Bt-1j*k/t*B3-U)/(N*N);B=B[np.ix_(ids,ids)]
                M=M.reshape(3,3);return (-B/k**2+(3*c/a-Nn/N)*M/k+M@M).ravel()
            s=solve_ivp(rhs,(k*d,0),(-G[ids]/k).ravel(),method='BDF',rtol=rtol,atol=rtol/100);assert s.success,s.message
            M=s.y[:,-1].reshape(3,3);F=-k*M
            A=F[:2,:2].copy();A[0,0]-=3*(w-K)
            p=np.r_[np.linalg.solve(A,[-6*w*(z-b),0]),0];pn=F@p
            # Check literal original material and Israel at v_A=1.
            m=np.array([0.,1.,0.,0.]);want,acc,_,_=o.boundary(t,k,expand(p),z*expand(p),m,z*m,np.zeros((4,4)),np.zeros(4))
            np.testing.assert_allclose(pack(want)[ids[:2]],pn[:2],atol=2e-10,rtol=2e-10)
            r=z*z-acc[1];c=o.divtrace(t,k,0,expand(p),z*expand(p),expand(pn))
            return r,p,c,M
        def f(v):
            r,*_=response(complex(*v));return [r.real,r.imag]
        guess=z0+1j*2*np.sqrt(3)*w/k;s=root(f,[guess.real,guess.imag],tol=1e-9);z=complex(*s.x);r,p,c,M=response(z,2e-10);assert abs(r)<2e-8
        C=k*c[1];row=dict(k=k,root=[z.real,z.imag],material_defect=abs(r),scaled_imag_shift=k*(z-z0).imag,predicted_imag_shift=2*np.sqrt(3)*w,scaled_harmonic=[C.real,C.imag],predicted_harmonic=[hlimit.real,hlimit.imag],harmonic_relative_error=abs(C-hlimit)/abs(hlimit),admittance_cross=[(k*M[1,0]).real,(k*M[1,0]).imag]);rows.append(row);print(json.dumps(row),flush=True)
    return rows

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args();import check_f8_original_retarded_all_sector as owner
    assert blob(Path(owner.__file__))=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins();a.receipt.write_text(json.dumps(dict(rows=fixture(owner),physical_admission=False),indent=2)+'\n')
if __name__=='__main__':main()
