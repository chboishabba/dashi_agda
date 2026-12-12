"""Integrated poloidal angular traces on a declared IGRF return-label band.
No physical upper-layer or plasma admission. Manufactured closure test only.
"""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.special import sph_harm_y
from numpy.polynomial.legendre import leggauss
from solar_earth_p0_igrf_mapping import R,coefficients,field,trace
from solar_earth_p0_mapped_transport import reduce,reconstruct
from elf_layer_ports import layer


def modes(lmax):
    return [(l,m) for l in range(1,lmax+1) for m in range(-l,l+1)]


def basis(x,lmax):
    n=x/np.linalg.norm(x); th=np.arccos(np.clip(n[2],-1,1)); ph=np.arctan2(n[1],n[0]); st=np.sin(th)
    if st<1e-9: raise ValueError('polar chart')
    et=np.array([np.cos(th)*np.cos(ph),np.cos(th)*np.sin(ph),-st]); ep=np.array([-np.sin(ph),np.cos(ph),0.])
    vals=[]
    for l,m in modes(lmax):
        _,d=sph_harm_y(l,abs(m),th,ph,diff_n=1)
        v=(et*d[0]+ep*d[1]/st)/np.sqrt(l*(l+1))
        vals.append(v.real if m==0 else np.sqrt(2)*(v.real if m>0 else v.imag))
    return np.column_stack(vals)


def samples(coeff,nlat,nlon,segments):
    g,h=coefficients(coeff); q,w=leggauss(nlat); lo,hi=np.sin(np.radians([20.,50.])); z=(lo+hi)/2+(hi-lo)*q/2; w=w*(hi-lo)/2
    rows=[]
    for s,weight in zip(z,w):
        p=np.arcsin(s)
        for l in (np.arange(nlon)+.5)*2*np.pi/nlon:
            x=R*np.array([np.cos(p)*np.cos(l),np.cos(p)*np.sin(l),s]); U=np.array([[-s*np.cos(l),-np.sin(l)],[-s*np.sin(l),np.cos(l)],[np.cos(p),0.]])
            a=trace(x,U,g,h,segments)
            if a['status']!='return' or x@field(x,g,h)>=0 or a['xyz'][-1]@a['B'][-1]<=0 or a['flux_error']>1e-5: raise ValueError('unresolved return-label support')
            a.update(U=U,weight=R*R*weight*2*np.pi/nlon); rows.append(a)
        print('label rows',len(rows),flush=True)
    return rows


def traces(rows,lmax):
    # Label coordinates are dimensionless Earth-radius lengths; u=r E_t.
    # Pullback of E.dx is a voltage covector, so weights integrate d(label)^2.
    N=np.array([a['U'].T@basis(a['xyz'][0],lmax)/R for a in rows]); S=np.array([a['Jhit'].T@basis(a['xyz'][-1],lmax)/R for a in rows]); return N,S


def magnetic(rows,lmax,omega):
    N,S=traces(rows,lmax); ds=np.array([a['ds'] for a in rows]); W=np.array([a['metric']*a['weight'] for a in rows])
    # Explicit reference line only: z=(.12+i omega), y=i omega in normalized
    # arclength, with declared 1-ohm impedance scale. Not physical Alfven data.
    z=.12+1j*omega;y=1j*omega;gamma=np.sqrt(z*y);u=gamma*ds
    a=(gamma/z/np.tanh(u))[...,None,None]*W;b=(-gamma/z/np.sinh(u))[...,None,None]*W
    L,C,D=reduce(a,b)
    Y=np.einsum('nki,nkj->ij',N,L@N+C@S)+np.einsum('nki,nkj->ij',S,C.transpose(0,2,1)@N+D@S)
    return Y,(N,S,a,b,W,ds,z,gamma)


def radial(table,lmax,f,step):
    n=len(modes(lmax)); A=np.zeros((3*n,3*n),complex); pieces=[]
    # PEC at ground. 0-2 km holds the first tabulated endpoint explicitly.
    # The 98-150 km test continuation is near-vacuum, not an admitted profile.
    gap=np.array([[98.,-300.,-300.,-300.],[150.,-300.,-300.,-300.]])
    for j,(l,m) in enumerate(modes(lmax)):
        bottom=layer(table,'median',f,l,step,low=0.,high=60000.,spherical=True)[0]
        middle=layer(table,'median',f,l,step,spherical=True)[0]
        upper=layer(gap,'median',f,l,step,low=98000.,high=150000.,spherical=True)[0]
        A[j,j]+=bottom[1,1]
        for k,B in enumerate((middle,upper)):
            ix=[k*n+j,(k+1)*n+j]; A[np.ix_(ix,ix)]+=B
        pieces.append((bottom,middle,upper))
    return A,pieces


def solve(rows,table,lmax,omega,step):
    Y,q=magnetic(rows,lmax,omega); n=len(Y); A,pieces=radial(table,lmax,7.83,step); A[-n:,-n:]+=Y
    # Independent manufactured incident power waves at lower/upper ports.
    P=np.zeros((3*n,2));P[0,0]=P[2*n,1]=1.; a=np.array([1.,.3j]);F=2*P@a
    x=np.linalg.solve(A+P@P.T,F); b=a-P.T@x
    natural=float(np.vdot(a,a).real-np.vdot(b,b).real)
    N,S,aa,bb,W,ds,z,gamma=q; v=x[-n:]; V,il,ir,p=reconstruct(aa,bb,N@v,S@v)
    direct=float(np.vdot(v,Y@v).real); tube=float(np.sum(p[:,0]-p[:,-1])); loss=0.
    nodes,weights=leggauss(12)
    for t,w in zip((nodes+1)/2,weights/2):
        u=gamma*ds; dv=V[:,:-1]*np.cosh(u*(1-t))[...,None]-V[:,1:]*np.cosh(u*t)[...,None]
        I=(W@dv[...,None])[...,0]*(gamma/z/np.sinh(u))[...,None]; inv=np.linalg.solve(W,I[...,None])[...,0]
        loss+=w*z.real*np.sum(ds*np.einsum('nki,nki->nk',I.conj(),inv).real)
    rloss=0.
    for j,(bottom,middle,upper) in enumerate(pieces):
        for B,e in [(bottom,np.array([0.,x[j]])),(middle,x[[j,n+j]]),(upper,x[[n+j,2*n+j]])]: rloss+=np.vdot(e,B@e).real
    err=max(abs(natural-rloss-tube),abs(tube-direct),abs(tube-loss)); assert err<1e-8
    assert np.linalg.eigvalsh((Y+Y.conj().T)/2).min()>-1e-10
    # Explicit weak adjoint for both endpoint currents, including complex data.
    lift=np.einsum('nki,nk->i',N,il[:,0])-np.einsum('nki,nk->i',S,ir[:,-1]); adj=np.linalg.norm(lift-Y@v);assert adj<1e-8
    return dict(Y=Y,x=x,power=p,xyz=np.array([r['xyz'] for r in rows]),natural=natural,radial_loss=float(rloss),tube_loss=tube,max_work_error=float(err),adjoint_error=float(adj))


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('profile',type=Path);p.add_argument('out',type=Path);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    inp=json.loads(a.input.read_text()); coeff=inp['coeffs'] if isinstance(inp,dict) else inp;table=np.loadtxt(a.profile,delimiter=',',skiprows=1);results=[];prev=None
    for nl,np_,seg,step in [(3,12,24,500.),(6,24,48,250.),(12,48,96,125.)]:
        rows=samples(coeff,nl,np_,seg);s=solve(rows,table,3,1.,step);area=sum(r['weight'] for r in rows);target=2*np.pi*R*R*(np.sin(np.radians(50))-np.sin(np.radians(20)))
        assert abs(area-target)<1e-12
        row=dict(labels=len(rows),segments=seg,radial_step=step,area=area,max_flux_error=max(r['flux_error'] for r in rows),**{k:v for k,v in s.items() if np.isscalar(v)})
        if prev is not None:row['relative_matrix_change']=float(np.linalg.norm(s['Y']-prev)/np.linalg.norm(s['Y']))
        prev=s['Y'];results.append(row);print(json.dumps(row),flush=True);np.savez_compressed(a.out/f'fields_{len(rows)}.npz',**s)
        (a.out/'receipt.json').write_text(json.dumps(dict(scope='IGRF_LABEL_BAND_MANUFACTURED_PASSIVE_WELD',rows=results,physical_admission=False),indent=2)+'\n')
if __name__=='__main__':main()
