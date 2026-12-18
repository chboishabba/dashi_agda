"""Full tangent angular reference; not a calibrated planetary model."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.constants import epsilon_0 as eps,mu_0 as mu
from scipy.linalg import solve_banded
from numpy.polynomial.legendre import leggauss
from solar_earth_p0_integrated_trace import basis,modes,samples,R
from solar_earth_p0_mapped_transport import reduce,reconstruct
from elf_layer_ports import layer
RE=6371200.


def vector_basis(x,lmax):
    p=basis(x,lmax);n=x/np.linalg.norm(x)
    return np.column_stack((p,np.cross(n,p.T).T))


def te_layer(table,f,l,step,low,high):
    n=int(round((high-low)/step));dz=(high-low)/n;z=low+(np.arange(n)+.5)*dz
    sigma=10**np.interp(z/1000,table[:,0],table[:,1]);omega=2*np.pi*f
    A=1j*omega*mu;Y=sigma+1j*omega*eps+l*(l+1)/((RE+z)**2*A)
    gamma=np.sqrt(A*Y);t=gamma*dz;yc=gamma/A
    a=yc/np.tanh(t);b=-yc/np.sinh(t);L,C,D=a[0],b[0],a[0]
    for i in range(1,n):
        q=D+a[i];L,C,D=L-C*C/q,-C*b[i]/q,a[i]-b[i]*b[i]/q
    return np.array([[L,C],[C,D]]),a,b,t,dz,sigma


def te_verify(q,e):
    B,a,b,t,dz,sigma=q;n=len(a);u=np.empty(n+1,complex);u[[0,-1]]=e
    band=np.zeros((3,n-1),complex);band[1]=a[:-1]+a[1:];band[0,1:]=b[1:-1];band[2,:-1]=b[1:-1]
    rhs=np.zeros(n-1,complex);rhs[0]-=b[0]*u[0];rhs[-1]-=b[-1]*u[-1];u[1:-1]=solve_banded((1,1),band,rhs)
    h0=a*u[:-1]+b*u[1:];h1=-(b*u[:-1]+a*u[1:]);ends=np.array([h0[0],-h1[-1]])
    nodes,weights=leggauss(16);loss=0.
    for s,w in zip((nodes+1)/2,weights/2):
        et=(u[:-1]*np.sinh(t*(1-s))+u[1:]*np.sinh(t*s))/np.sinh(t)
        loss+=w*dz*np.sum(sigma*abs(et)**2)
    work=np.vdot(e,B@e).real;rel=abs(work-loss)/max(abs(work),1e-100)
    assert np.linalg.eigvalsh((B+B.conj().T)/2).min()>-1e-10
    assert np.linalg.norm(ends-B@e)/max(1.,np.linalg.norm(ends))<1e-9
    assert np.max(abs(h0[1:]-h1[:-1]))/max(1.,np.max(abs(h0)))<1e-9
    assert rel<1e-7,rel
    return float(rel)


def magnetic(rows,lmax,omega):
    N=np.array([a['U'].T@vector_basis(a['xyz'][0],lmax)/R for a in rows]);S=np.array([a['Jhit'].T@vector_basis(a['xyz'][-1],lmax)/R for a in rows])
    ds=np.array([a['ds'] for a in rows]);W=np.array([a['metric']*a['weight'] for a in rows]);z=.12+1j*omega;gamma=np.sqrt(z*1j*omega);u=gamma*ds
    a=(gamma/z/np.tanh(u))[...,None,None]*W;b=(-gamma/z/np.sinh(u))[...,None,None]*W
    L,C,D=reduce(a,b);Y=np.einsum('nki,nkj->ij',N,L@N+C@S)+np.einsum('nki,nkj->ij',S,C.transpose(0,2,1)@N+D@S)
    return Y,(N,S,a,b,W,ds,z,gamma)


def radial(table,lmax,f,step,upper_gap=True):
    mm=modes(lmax);n=2*len(mm);nb=3 if upper_gap else 2;A=np.zeros((nb*n,nb*n),complex);gap=np.array([[98.,-300.,-300.,-300.],[150.,-300.,-300.,-300.]])
    for j,(l,m) in enumerate(mm+mm):
        for k,(t,lo,hi) in enumerate(((table,0.,60000.),(table,60000.,98000.),(gap,98000.,150000.))[:nb]):
            B=(layer(t,'median',f,l,step,low=lo,high=hi,spherical=True) if j<len(mm) else te_layer(t,f,l,step,lo,hi))[0]
            if k==0:A[j,j]+=B[1,1]
            else:
                ix=[(k-1)*n+j,k*n+j];A[np.ix_(ix,ix)]+=B
    return A




def radial_ground(table,lmax,f,step,ground_admittance,upper_gap=False):
    """Open the actual lower radial face and close by a supplied coupled
    ground admittance in the SAME spherical tangent harmonic coordinates.
    Ground loss remains environmental; not a receiving port.
    No physical ground model inferred from the reference atmosphere.
    """
    mm=modes(lmax);n=2*len(mm);nb=3 if upper_gap else 2
    Y=np.asarray(ground_admittance,complex)
    if Y.shape!=(n,n) or not np.isfinite(Y).all():
        raise ValueError("ground harmonic support")
    H=lambda A:(A+A.conj().T)/2
    if np.linalg.eigvalsh(H(Y)).min() < -1e-10*max(np.linalg.norm(Y,2),1e-300):
        raise ValueError("nonpassive ground")
    A=np.zeros(((nb+1)*n,(nb+1)*n),complex)
    gap=np.array([[98.,-300.,-300.,-300.],[150.,-300.,-300.,-300.]])
    for j,(l,m) in enumerate(mm+mm):
        for k,(t,lo,hi) in enumerate(((table,0.,60000.),(table,60000.,98000.),(gap,98000.,150000.))[:nb]):
            B=(layer(t,'median',f,l,step,low=lo,high=hi,spherical=True) if j<len(mm) else te_layer(t,f,l,step,lo,hi))[0]
            ix=[k*n+j,(k+1)*n+j];A[np.ix_(ix,ix)]+=B
    Q=A.copy();Q[:n,:n]+=Y
    if np.linalg.cond(Q[:n,:n])>1e12:raise ValueError("unresolved ground Schur inverse")
    X=-np.linalg.solve(Q[:n,:n],Q[:n,n:])
    U=np.vstack((X,np.eye(nb*n)))
    effective=Q[n:,n:]+Q[n:,:n]@X
    environmental=H(U.conj().T@H(A)@U)
    ground=H(X.conj().T@H(Y)@X)
    residual=np.linalg.norm(H(effective)-environmental-ground)/max(np.linalg.norm(H(effective)),1e-300)
    if residual>1e-7:raise ValueError("unresolved ground work lift")
    return dict(admittance=effective,ground_trace=X,ground_loss=ground,
                atmosphere_loss=environmental,work_residual=float(residual),
                physical_admission=False,continuum_certified=False)


def solve(rows,table,lmax,step):
    Y,q=magnetic(rows,lmax,1.);n=len(Y);half=n//2;Ar=radial(table,lmax,7.83,step);A=Ar.copy();A[-n:,-n:]+=Y
    P=np.zeros((3*n,2));P[0,0]=1.;P[2*n,1]=1.;incident=np.array([1.,.3j]);x=np.linalg.solve(A+P@P.T,2*P@incident);out=incident-P.T@x
    admission=np.vdot(incident,incident).real-np.vdot(out,out).real
    N,S,a,b,W,ds,z,gamma=q;v=x[-n:];V,il,ir,p=reconstruct(a,b,N@v,S@v)
    loss=0.;nodes,weights=leggauss(12)
    for t,w in zip((nodes+1)/2,weights/2):
        u=gamma*ds;dv=V[:,:-1]*np.cosh(u*(1-t))[...,None]-V[:,1:]*np.cosh(u*t)[...,None];I=(W@dv[...,None])[...,0]*(gamma/z/np.sinh(u))[...,None]
        loss+=w*z.real*np.sum(ds*np.einsum('nki,nki->nk',I.conj(),np.linalg.solve(W,I[...,None])[...,0]).real)
    tube=np.vdot(v,Y@v).real;rad=np.vdot(x,Ar@x).real
    lift=np.einsum('nki,nk->i',N,il[:,0])-np.einsum('nki,nk->i',S,ir[:,-1]);adj=np.linalg.norm(lift-Y@v)
    residual=max(abs(admission-rad-tube),abs(tube-loss),abs(tube-np.sum(p[:,0]-p[:,-1])))
    assert residual<1e-8 and adj<1e-8 and np.linalg.eigvalsh((Y+Y.conj().T)/2).min()>-1e-9
    return Y,dict(admission=float(admission),radial_loss=float(rad),tube_loss=float(tube),work_residual=float(residual),adjoint=float(adj),cross_block_relative=float(np.linalg.norm(Y[:half,half:])/np.linalg.norm(Y)),upper_toroidal_squared_coordinate_fraction=float(np.linalg.norm(v[half:])**2/np.linalg.norm(v)**2))


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('profile',type=Path);a=p.parse_args();inp=json.loads(a.input.read_text());coeff=inp['coeffs'] if isinstance(inp,dict) else inp;table=np.loadtxt(a.profile,delimiter=',',skiprows=1)
    G=np.zeros((30,30));z,w=leggauss(6)
    for s,weight in zip(z,w):
        for ph in (np.arange(16)+.5)*2*np.pi/16:
            B=vector_basis(np.array([np.sqrt(1-s*s)*np.cos(ph),np.sqrt(1-s*s)*np.sin(ph),s]),3);G+=weight*2*np.pi/16*(B.T@B)
    gram=float(np.linalg.norm(G-np.eye(30)));assert gram<1e-12
    errs=[];splits=[]
    for l in (1,2,3):
        for f in (7.83,14.3,33.8):
            for step in (500.,250.,125.):
                q=te_layer(table,f,l,step,60000.,98000.);L=te_layer(table,f,l,step,60000.,79000.)[0];D=te_layer(table,f,l,step,79000.,98000.)[0];C=np.array([L[0,1],D[1,0]])
                split=np.diag([L[0,0],D[1,1]])-np.outer(C,C)/(L[1,1]+D[0,0]);er=np.linalg.norm(split-q[0])/np.linalg.norm(q[0]);assert er<1e-9;splits.append(float(er))
                for e in (np.array([1.,0.]),np.array([0.,1.]),np.array([1.,1j])):errs.append(te_verify(q,e))
    result=dict(scope='FULL_TANGENT_REFERENCE_NOT_PHYSICAL_ADMISSION',gram=gram,te_excitations=len(errs),te_max_loss_error=max(errs),te_split_checks=len(splits),te_split_error=max(splits),rows=[],physical_admission=False)
    prev=None
    for nl,np_,seg,step in [(6,24,48,250.),(12,48,96,125.)]:
        rows=samples(coeff,nl,np_,seg);Y,rec=solve(rows,table,3,step);rec.update(labels=len(rows),segments=seg,radial_step=step,max_flux_error=max(r['flux_error'] for r in rows))
        if prev is not None:rec['relative_matrix_change']=float(np.linalg.norm(Y-prev)/np.linalg.norm(Y))
        prev=Y;result['rows'].append(rec);print(json.dumps(result),flush=True)
if __name__=='__main__':main()
