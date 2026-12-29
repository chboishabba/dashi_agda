"""Normalized thin cavity/sheet/IGRF reference; not Earth calibration."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix,diags,bmat,block_diag,vstack,csr_matrix
from scipy.sparse.linalg import splu,eigsh
from numpy.polynomial.legendre import leggauss
from solar_earth_p0_planetary_shell import mesh
from solar_earth_p0_alfven_shell import sheet
from solar_earth_p0_igrf_mapping import ports
from solar_earth_p0_mapped_transport import line_blocks,reduce,reconstruct


def stiffness(m):
    v,f,_,_,_,area,n,c,grad,mass=m
    local=area[:,None,None]*np.einsum('fik,fjk->fij',grad,grad)
    return coo_matrix((local.ravel(),(np.repeat(f,3,axis=1).ravel(),np.tile(f,(1,3)).ravel())),shape=(len(v),len(v))).tocsr()


def ideal(m):
    S=stiffness(m); inv=diags(1/np.sqrt(m[-1]))
    lam=np.sort(eigsh(inv@S@inv,k=16,which='SM',return_eigenvectors=False,tol=1e-10))
    assert abs(lam[0])<1e-8
    return float(max(abs(lam[1:]/np.repeat([2.,6.,12.],[3,5,7])-1)))


def prepare(m,rows,omega,variant,eta=1.):
    v,f,_,_,_,area,n,c,grad,mass=m; nv=len(v)
    S=stiffness(m); K,ped,hall=sheet(m,variant); g=.8*mass
    N,T,used=ports(m,rows,.18); ds=np.array([x['ds'] for x in used]); w=np.array([x['metric']*x['weight'] for x in used])
    a,b=line_blocks(w,ds,omega); l,k,r=reduce(a,b)
    L,C,R=map(lambda x:block_diag(list(x),format='csr'),(l,k,r)); Y=bmat([[L,C],[C.T,R]],format='csr')
    P=vstack((N,T),format='csr'); z=.15+1j*omega; Q=S/z
    A=bmat([[1j*omega*diags(mass)+Q,-eta*Q],[-eta*Q,K+diags(g)+eta**2*Q]],format='csc')
    U=bmat([[csr_matrix((P.shape[0],nv)),P]],format='csr'); fac=splu(A)
    Z=fac.solve(U.T.toarray().astype(complex)); small=np.eye(U.shape[0])+Y@(U@Z)
    return dict(m=m,omega=omega,eta=eta,ped=ped,hall=hall,g=g,N=N,T=T,used=used,ds=ds,w=w,a=a,b=b,A=A,U=U,Y=Y,fac=fac,Z=Z,small=small,z=z)


def solve(q,j,source):
    m=q['m']; v,f,_,_,_,area,n,c,grad,mass=m; nv=len(v); g=q['g']; eta=q['eta']; omega=q['omega']; z=q['z']
    rhs=np.r_[j,g*source]; x0=q['fac'].solve(rhs.astype(complex)); U,Y=q['U'],q['Y']; x=x0-q['Z']@np.linalg.solve(q['small'],Y@(U@x0)); V,phi=x[:nv],x[nv:]
    gradfield=lambda y:np.einsum('fi,fij->fj',y[f],grad)
    E=-gradfield(phi); I=-gradfield(V-eta*phi)/z; J=q['ped'][:,None]*E+q['hall'][:,None]*np.cross(n,E)
    heat=np.einsum('fi,fi->f',E.conj(),J).real; cavity_heat=.15*np.sum(abs(I)**2,axis=1)
    horizontal=(V[f].mean(1)[:,None]*I.conj()).real
    interface=eta*np.einsum('fi,fi->f',E.conj(),I).real
    inc=g*(source-phi); N,T=q['N'],q['T']; vn=(N@phi).reshape(-1,2); vs=(T@phi).reshape(-1,2)
    W,il,ir,p=reconstruct(q['a'],q['b'],vn,vs); ds,w=q['ds'],q['w']; zz=.12+1j*omega; gam=np.sqrt(zz*1j*omega); u=gam*ds
    nodes,weights=leggauss(12); loss=0.
    for t,beta in zip((nodes+1)/2,weights/2):
        a0=W[:,:-1]*np.cosh(u*(1-t))[...,None]-W[:,1:]*np.cosh(u*t)[...,None]
        current=(w@a0[...,None])[...,0]*(gam/zz/np.sinh(u))[...,None]
        loss+=beta*.12*np.sum(ds*np.einsum('nki,nki->nk',current.conj(),np.linalg.solve(w,current[...,None])[...,0]).real)
    pc=float(np.vdot(V,j).real); pm=float(np.vdot(source,inc).real); sr=float(np.sum(abs(inc)**2/g)); cl=float(area@cavity_heat); sl=float(area@heat); pi=float(area@interface)
    rc=pc-cl-pi; rs=pm+pi-sr-sl-loss; resid=float(np.linalg.norm(q['A']@x+U.T@(Y@(U@x))-rhs)); rl=float(abs(np.sum(p[:,0]-p[:,-1])-loss))
    assert max(abs(rc),abs(rs),resid,rl,abs(inc.sum()),abs(j.sum()))<1e-8
    assert min(cl,sl,loss,sr)>=-1e-10
    return dict(V=V,phi=phi,E=E,J=J,I=I,horizontal=horizontal,interface=interface,power=p,cavity_heat=cavity_heat,heat=heat,cavity_input=pc,magnetic_source_work=pm,source_loss=sr,cavity_loss=cl,sheet_loss=sl,line_loss=float(loss),interface_work=pi,cavity_residual=rc,sheet_residual=rs,global_residual=rc+rs,operator_residual=resid,line_residual=rl)


def main():
    p=argparse.ArgumentParser();p.add_argument('mapping',type=Path);p.add_argument('out',type=Path);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    d=np.load(a.mapping); rows=[{k:d[k][i] for k in d.files} for i in range(len(d['lat']))]; results=[]; eig=[]
    for level in (2,3,4,5):
        eig.append(dict(level=level,error=ideal(mesh(level))))
    for level in (3,4):
        m=mesh(level);v,f,*_=m;mass=m[-1]; j=mass*v[:,1];j-=mass*j.sum()/mass.sum();source=2*v[:,0]*np.exp(-((abs(v[:,2])-.8)/.23)**2)
        for omega in (0.8,1.4,2.4,3.5):
            for variant in (False,True):
                q=prepare(m,rows,omega,variant)
                for case,jj,ss in [('cavity',j,source*0),('magnetic',j*0,source),('both',j,source),('neither',j*0,source*0)]:
                    r=solve(q,jj,ss); results.append(dict(level=level,omega=omega,variant=variant,case=case,coupled=True,**{k:x for k,x in r.items() if np.isscalar(x)}))
                    if level==4 and omega==1.4 and case=='both': np.savez_compressed(a.out/('variant.npz' if variant else 'baseline.npz'),vertices=v,faces=f,centers=m[7],area=m[5],xyz=np.array([x['xyz'] for x in q['used']]),**r)
                assert max(abs(results[-1][k]) for k in ('cavity_input','magnetic_source_work','line_loss','sheet_loss','cavity_loss'))==0
            q=prepare(m,rows,omega,False,0.);r=solve(q,j,source*0);assert np.max(abs(r['phi']))<1e-12
            results.append(dict(level=level,omega=omega,variant=False,case='cavity',coupled=False,**{k:x for k,x in r.items() if np.isscalar(x)}))
        print('completed level',level,flush=True)
    rec=dict(scope='NORMALIZED_THIN_CAVITY_IGRF_REFERENCE_NOT_CALIBRATED_EARTH',ideal=eig,rows=results,physical_admission=False)
    (a.out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
    print('solves',len(results),'max residuals',{k:max(abs(r[k]) for r in results) for k in ('global_residual','cavity_residual','sheet_residual','operator_residual','line_residual')},flush=True)
if __name__=='__main__':main()
