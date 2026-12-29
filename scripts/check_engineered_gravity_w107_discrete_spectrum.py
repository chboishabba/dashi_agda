"""Frozen finite-grid spectrum of the actual W106 update. Diagnostic only."""
import argparse,json,types
from pathlib import Path
import numpy as np
from scipy.linalg import eig
from check_engineered_gravity_w106_retarded_w97 import Evolution,pack,unpack,free,V,ii,jj
from check_engineered_gravity_w106_subsidiary_source import blob,maxabs

def matrix(owner,fun,t,k,cells):
    n=np.linspace(0,.125,cells+1);dn=n[1];Nn=len(n);z=15*Nn;dim=2*z+8
    o=types.SimpleNamespace(boundary=owner.boundary,geo=owner.geo,divtrace=owner.divtrace,coefficients=lambda:fun)
    zero=np.zeros((5,5),complex);C=np.zeros((4,4));R=np.zeros(4);m=np.zeros(4)
    ev=Evolution(o,k,n,lambda t:(np.zeros((Nn,5,5)),C,R,np.zeros((Nn,5))))
    A=np.zeros((dim,dim),complex);A[:z,z:2*z]=np.eye(z);A[2*z:2*z+4,2*z+4:]=np.eye(4)
    def pidx(i):return np.arange(15*i,15*i+15)
    def vidx(i):return z+pidx(i)
    def block(rows,cols,B):A[np.ix_(rows,cols)]+=B
    matidx=np.arange(2*z,dim);maccidx=np.arange(2*z+4,dim)
    cols=np.r_[pidx(0),vidx(0),matidx];G=np.empty((15,len(cols)),complex);H=np.empty((4,len(cols)),complex)
    for j,x in enumerate(np.eye(len(cols))):
        pn,acc,_,_=owner.boundary(t,k,unpack(x[:15]),unpack(x[15:30]),x[30:34],x[34:],C,R);G[:,j]=pack(pn);H[:,j]=acc
    block(maccidx,cols,H)
    outcols=np.r_[pidx(Nn-1),vidx(Nn-1)];Go=np.empty((15,30),complex);N=owner.geo(t,n[-1])[2]
    for j,x in enumerate(np.eye(30)):
        p=unpack(x[:15]);v=unpack(x[15:]);Go[:,j]=ev.inv@np.r_[-free(v/N),-V.T@owner.divtrace(t,k,n[-1],p,v,zero)]
    I=np.eye(15)
    for i,x in enumerate(n):
        a,c,N,Nnormal,_=owner.geo(t,x);Bt,B1,B2,B3,U=fun(t,x);dr=Nnormal/N-3*c/a;rows=vidx(i)
        block(rows,pidx(i),-(2*N*N/dn**2+N*N*k*k/a**2)*I+1j*k/t*B3+U);block(rows,vidx(i),Bt)
        if i==0:
            block(rows,pidx(1),2*N*N/dn**2*I);block(rows,cols,N*N*(dr-2/dn)*G)
        elif i==Nn-1:
            block(rows,pidx(i-1),2*N*N/dn**2*I);block(rows,outcols,N*N*(dr+2/dn)*Go)
        else:
            block(rows,pidx(i+1),N*N*(1/dn**2+dr/(2*dn))*I);block(rows,pidx(i-1),N*N*(1/dn**2-dr/(2*dn))*I)
    inactive=[j for j,(a,b) in enumerate(zip(ii,jj)) if a<4 and b==4];active=np.delete(np.arange(dim),inactive+[z+i for i in inactive])
    A=A[np.ix_(active,active)];rng=np.random.default_rng(107);x=rng.normal(size=len(active))+1j*rng.normal(size=len(active));y=np.zeros(dim,complex);y[active]=x
    np.testing.assert_allclose(A@x,ev.rhs(t,y)[active],rtol=2e-12,atol=2e-9)
    return A,active,ev

def fixture(owner,ks=(0.,32.,128.,512.),meshes=(8,16,32)):
    fun=owner.coefficients();rows=[]
    for k in ks:
        for cells in meshes:
            t=1.025;A,active,ev=matrix(owner,fun,t,k,cells);lam,vec=eig(A,check_finite=False);j=np.argmax(lam.real);dt=min(.1*.125/cells,.1/(1+k));x=dt*lam;R=1+x+x*x/2+x**3/6+x**4/24
            y=np.zeros(2*len(ev.n)*15+8,complex);y[active]=vec[:,j];p,pt,m,mv=ev.split(y)
            norm=float(np.linalg.norm(m));trans=float(np.linalg.norm(m[[1,2]])/norm) if norm else None
            _,diag=ev.rhs(t,y,True);target=complex(.5,np.sign(lam[j].imag)*np.sqrt(3)/2)/t
            row=dict(k=k,cells=cells,dimension=len(A),max_real=float(lam[j].real),leading_imag=float(lam[j].imag),max_abs=float(max(abs(lam))),rk4_max_growth=float(np.log(max(abs(R)))/dt),transverse_material_fraction=trans,independent_harmonic_per_material=maxabs(diag['harmonic'])/norm if norm else None,transverse_frozen_root_distance=float(abs(lam[j]-target)));rows.append(row);print(json.dumps(row),flush=True)
    return rows

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args();import check_f8_original_retarded_all_sector as owner
    assert blob(Path(owner.__file__))=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins();a.receipt.write_text(json.dumps(dict(rows=fixture(owner),physical_admission=False),indent=2)+'\n')
if __name__=='__main__':main()
