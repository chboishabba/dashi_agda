"""Normalized differential flux-ribbon transmission lines on existing shell.
Uniform effective R,L,C along each dipole arc; not calibrated MHD or an actuator.
RMS phasors, e^(i omega t). Integrated line power, not volumetric Poynting flux.
"""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import spsolve
from numpy.polynomial.legendre import leggauss
from solar_earth_p0_planetary_shell import mesh


def arc(z):
    # Dipole r=L sin^2(theta); exact arc between unit-radius footpoints.
    L=1/(1-z*z)
    return L*(z*np.sqrt(1+3*z*z)+np.arcsinh(np.sqrt(3)*z)/np.sqrt(3))


def ribbons(m,cap=4.):
    v,f,edges,G,C,area,n,c,grad,mass=m
    ix={tuple(np.round(a,12)):i for i,a in enumerate(v)}
    rows=[]; ns=[]; ss=[]; lengths=[]; weights=[]; xyz=[]
    for a,b in edges:
        if min(v[a,2],v[b,2])<=1e-8 or max(v[a,2],v[b,2])>=np.sqrt(1-1/cap): continue
        def mirror(i):
            p=v[i].copy();p[2]*=-1;return ix[tuple(np.round(p,12))]
        aa,bb=mirror(a),mirror(b)
        ns.append((a,b)); ss.append((aa,bb)); lengths.append((arc(v[a,2])+arc(v[b,2]))/2)
        weights.append((mass[a]+mass[b])/6)
        xyz.append((a,b,aa,bb))
    def diff(p):
        return coo_matrix((np.tile([-1.,1.],len(p)),(np.repeat(np.arange(len(p)),2),np.asarray(p).ravel())),shape=(len(p),len(v))).tocsr()
    return diff(ns),diff(ss),np.array(lengths),np.array(weights),np.array(xyz)


def sheet(m,variant):
    v,f,edges,G,C,area,n,c,grad,mass=m
    z=c[:,2]; oval=np.exp(-((np.abs(z)-.82)/.16)**2)
    ped=.6+1.3*oval*(1+.25*c[:,0]); hall=.7*ped*np.sign(z)
    if variant: ped=ped*(1-.35*oval*(1+z)/2)
    kg=area[:,None,None]*(ped[:,None,None]*np.einsum('fik,fjk->fij',grad,grad)+hall[:,None,None]*np.einsum('fik,fjk->fij',grad,np.cross(n[:,None,:],grad)))
    K=coo_matrix((kg.ravel(),(np.repeat(f,3,axis=1).ravel(),np.tile(f,(1,3)).ravel())),shape=(len(v),len(v))).tocsr()
    return K,ped,hall


def line(omega,d,w):
    # Per-length impedance Z and admittance Y, scaled by positive ribbon metric.
    # Positive R, L, C; shunt G=0. DC limit handled separately.
    Z=(.12+1j*omega)/w; Y=1j*omega*w
    if omega==0:
        q=1/(Z*d); return Z,Y,np.zeros_like(Z),q,-q
    gamma=np.sqrt(Z*Y); yc=gamma/Z; u=gamma*d
    return Z,Y,gamma,yc/np.tanh(u),-yc/np.sinh(u)


def along(omega,d,w,vn,vs,t):
    Z,Y,gamma,_,_=line(omega,d,w); x=d[:,None]*np.asarray(t)[None,:]
    if omega==0:
        V=vn[:,None]+(vs-vn)[:,None]*np.asarray(t); I=np.broadcast_to(((vn-vs)/(Z*d))[:,None],V.shape)
    else:
        g=gamma[:,None]; den=np.sinh(g*d[:,None]); a=g*(d[:,None]-x); b=g*x
        V=(vn[:,None]*np.sinh(a)+vs[:,None]*np.sinh(b))/den
        I=(g/Z[:,None])*(vn[:,None]*np.cosh(a)-vs[:,None]*np.cosh(b))/den
    return V,I,(V*I.conj()).real


def solve(m,r,omega,variant=False):
    v,f,edges,G,C,area,n,c,grad,mass=m; N,S,d,w,pairs=r
    K,ped,hall=sheet(m,variant); Z,Y,gamma,y0,y1=line(omega,d,w)
    A=K+N.T@diags(y0)@N+S.T@diags(y0)@S+N.T@diags(y1)@S+S.T@diags(y1)@N
    g=.8*mass; source=2*v[:,0]*np.exp(-((np.abs(v[:,2])-.8)/.23)**2)
    phi=spsolve(A+diags(g),g*source); incoming=g*(source-phi)
    vn=N@phi; vs=S@phi; inorth=y0*vn+y1*vs; isouth=y1*vn+y0*vs
    E=-np.einsum('fi,fij->fj',phi[f],grad); Jp=ped[:,None]*E; Jh=hall[:,None]*np.cross(n,E); J=Jp+Jh
    heat=np.einsum('fi,fi->f',E.conj(),J).real
    pn=(vn*inorth.conj()).real; ps=(vs*isouth.conj()).real
    # Independent Gauss integration of distributed ohmic loss.
    t,q=leggauss(96); V,I,_=along(omega,d,w,vn,vs,(t+1)/2)
    loss=(Z.real*d/2)*((abs(I)**2)@q)
    line_res=float(np.max(np.abs(pn+ps-loss)))
    source_work=float(np.vdot(source,incoming).real); source_loss=float(np.sum(abs(incoming)**2/g)); sheet_loss=float(area@heat); line_loss=float(loss.sum())
    ledger=source_work-source_loss-sheet_loss-line_loss
    cont=float(np.linalg.norm(K@phi+N.T@inorth+S.T@isouth-incoming))
    t=np.linspace(0,1,65); V,I,power=along(omega,d,w,vn,vs,t)
    assert max(abs(ledger),cont,line_res,abs(incoming.sum()))<1e-9
    assert np.max(np.abs(np.einsum('fi,fi->f',E.conj(),Jh).real))<1e-10
    assert np.min(heat)>-1e-10 and np.min(loss)>-1e-10
    assert np.max(np.diff(power,axis=1))<1e-10
    assert np.allclose(I[:,0],inorth) and np.allclose(I[:,-1],-isouth)
    return dict(phi=phi,E=E,J=J,heat=heat,incoming=incoming,power=power,V=V,I=I,loss=loss,pn=pn,ps=ps,source_work=source_work,source_loss=source_loss,sheet_loss=sheet_loss,line_loss=line_loss,ledger=ledger,continuity=cont,line_residual=line_res)


def main():
    p=argparse.ArgumentParser();p.add_argument('--level',type=int,default=4,choices=range(2,5));p.add_argument('--out',type=Path,default=Path('planetary-flux-output'));a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    m=mesh(a.level);r=ribbons(m); freq=np.r_[0.,np.geomspace(.08,5.,24)]; results=[]
    for w in freq:
        base,variant=solve(m,r,w),solve(m,r,w,True)
        results.append(dict(omega=float(w),**{tag:{k:v for k,v in x.items() if np.isscalar(v)} for tag,x in [('base',base),('variant',variant)]}))
    # A common illustrative frequency, not an optimized physical drive.
    base,variant=solve(m,r,1.),solve(m,r,1.,True)
    np.savez_compressed(a.out/'flux_fields.npz',vertices=m[0],faces=m[1],centers=m[7],area=m[5],pairs=r[4],lengths=r[2],weights=r[3],**{tag+'_'+k:v for tag,x in [('base',base),('variant',variant)] for k,v in x.items()})
    out=dict(scope='NORMALIZED_DIFFERENTIAL_FLUX_RIBBONS_NOT_EARTH_CALIBRATION',vertices=len(m[0]),faces=len(m[1]),ribbons=len(r[2]),sweep=results,physical_admission=False)
    (a.out/'receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='sweep'}));print('max residuals', {k:max(abs(x[t][k]) for x in results for t in ('base','variant')) for k in ('ledger','continuity','line_residual')})
    print('omega=1', {tag:{k:v for k,v in x.items() if np.isscalar(v)} for tag,x in [('base',base),('variant',variant)]})

if __name__=='__main__':main()
