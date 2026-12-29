"""Normalized dipole/spherical-sheet reference, NOT calibrated Earth or actuation.
P1 weak current continuity, Hall/Pedersen work, finite source and conjugate links.
Export identical solved geometry/fields for visualization; no inferred Poynting vector.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.spatial import ConvexHull
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import spsolve


def mesh(level=3):
    v=np.vstack((np.eye(3),-np.eye(3))).tolist()
    f=ConvexHull(v).simplices.tolist()
    for _ in range(level):
        cache={}; new=[]
        def mid(a,b):
            k=tuple(sorted((a,b)))
            if k not in cache:
                x=np.array(v[a])+v[b]; cache[k]=len(v); v.append((x/np.linalg.norm(x)).tolist())
            return cache[k]
        for a,b,c in f:
            d,e,g=mid(a,b),mid(b,c),mid(c,a)
            new.extend([(a,d,g),(d,b,e),(g,e,c),(d,e,g)])
        f=new
    v=np.array(v); f=np.array(f)
    for t in f:
        a,b,c=v[t]
        if np.dot(np.cross(b-a,c-a),a+b+c)<0: t[[1,2]]=t[[2,1]]
    edges=sorted({tuple(sorted((t[i],t[(i+1)%3]))) for t in f for i in range(3)})
    lookup={e:i for i,e in enumerate(edges)}
    G=coo_matrix((np.tile([-1,1],len(edges)),(np.repeat(np.arange(len(edges)),2),np.array(edges).ravel())),shape=(len(edges),len(v))).tocsr()
    rr=[];cc=[];ss=[]
    for i,t in enumerate(f):
        for j in range(3):
            a,b=t[j],t[(j+1)%3]; rr.append(i);cc.append(lookup[tuple(sorted((a,b)))]);ss.append(1 if a<b else -1)
    C=coo_matrix((ss,(rr,cc)),shape=(len(f),len(edges))).tocsr()
    assert (C@G).nnz==0 and np.all(np.asarray(C.sum(axis=0))==0)
    assert len(v)-len(edges)+len(f)==2
    x=v[f]; cross=np.cross(x[:,1]-x[:,0],x[:,2]-x[:,0]); area=np.linalg.norm(cross,axis=1)/2
    normal=cross/(2*area[:,None]); center=x.mean(axis=1); center/=np.linalg.norm(center,axis=1)[:,None]
    grad=np.stack([np.cross(normal,x[:,2]-x[:,1]),np.cross(normal,x[:,0]-x[:,2]),np.cross(normal,x[:,1]-x[:,0])],axis=1)/(2*area[:,None,None])
    mass=np.bincount(f.ravel(),weights=np.repeat(area/3,3),minlength=len(v))
    return v,f,edges,G,C,area,normal,center,grad,mass


def dipole(x):
    x=np.asarray(x); r=np.linalg.norm(x,axis=-1,keepdims=True); u=x/r
    return (3*u[...,2:3]*u-np.array([0,0,1]))/r**3


def solve(m,variant=False):
    v,f,edges,G,C,area,n,c,grad,mass=m
    z=c[:,2]; lon=np.arctan2(c[:,1],c[:,0]); oval=np.exp(-((np.abs(z)-.82)/.16)**2)
    ped=.6+1.3*oval*(1+.25*c[:,0]); hall=.7*ped*np.sign(z)
    # Arbitrary comparison medium, not a reachable planetary intervention.
    if variant: ped=ped*(1-.35*oval*(1+z)/2)
    kg=area[:,None,None]*(ped[:,None,None]*np.einsum('fik,fjk->fij',grad,grad)+hall[:,None,None]*np.einsum('fik,fjk->fij',grad,np.cross(n[:,None,:],grad)))
    K=coo_matrix((kg.ravel(),(np.repeat(f,3,axis=1).ravel(),np.tile(f,(1,3)).ravel())),shape=(len(v),len(v))).tocsr()
    # Passive conjugate connection in aligned dipole coordinates; separate from source.
    ix={tuple(np.round(a,12)):i for i,a in enumerate(v)}; pairs=[]
    for i,a in enumerate(v):
        if a[2]>1e-10:
            b=a.copy(); b[2]*=-1; pairs.append((i,ix[tuple(np.round(b,12))]))
    pairs=np.array(pairs); w=.15*np.minimum(mass[pairs[:,0]],mass[pairs[:,1]])
    Q=coo_matrix((np.tile([-1,1],len(pairs)),(np.repeat(np.arange(len(pairs)),2),pairs.ravel())),shape=(len(pairs),len(v))).tocsr()
    Kc=Q.T@diags(w)@Q
    # Finite voltage-source boundary with common return. Manufactured source only.
    source=2*v[:,0]*np.exp(-((np.abs(v[:,2])-.8)/.23)**2)
    g=.8*mass
    phi=spsolve(K+Kc+diags(g),g*source)
    incoming=g*(source-phi); conjugate=w*(Q@phi)
    E=-np.einsum('fi,fij->fj',phi[f],grad)
    Jp=ped[:,None]*E; Jh=hall[:,None]*np.cross(n,E); J=Jp+Jh
    heat=np.einsum('fi,fi->f',E,J); hall_work=np.einsum('fi,fi->f',E,Jh)
    source_work=float(source@incoming); source_loss=float(np.sum(incoming**2/g)); sheet_loss=float(area@heat); conjugate_loss=float(np.sum(conjugate**2/w))
    ledger=source_work-source_loss-sheet_loss-conjugate_loss
    residual=np.linalg.norm(K@phi+Kc@phi-incoming)
    assert abs(incoming.sum())<1e-10 and residual<1e-10 and abs(ledger)<1e-10
    assert np.max(np.abs(hall_work))<1e-10 and np.min(heat)>=-1e-12
    assert np.isclose(phi@(K@phi),sheet_loss)
    return dict(phi=phi,E=E,J=J,Jp=Jp,Jh=Jh,heat=heat,ped=ped,hall=hall,source=source,incoming=incoming,conjugate=conjugate,pairs=pairs,source_work=source_work,source_loss=source_loss,sheet_loss=sheet_loss,conjugate_loss=conjugate_loss,ledger=ledger,current_residual=float(residual))


def vtk(path,m,a,b):
    v,f,*_=m
    with open(path,'w') as out:
        out.write('# vtk DataFile Version 3.0\nNormalized spherical sheet comparison (not Earth calibration)\nASCII\nDATASET POLYDATA\n')
        out.write(f'POINTS {len(v)} double\n'); np.savetxt(out,v)
        out.write(f'POLYGONS {len(f)} {4*len(f)}\n'); np.savetxt(out,np.c_[np.full(len(f),3),f],fmt='%d')
        for domain,n,keys in [('POINT_DATA',len(v),['phi','incoming']),('CELL_DATA',len(f),['E','J','Jp','Jh','heat','ped','hall'])]:
            out.write(f'{domain} {n}\n')
            for key in keys:
                for name,value in [('base_'+key,a[key]),('variant_'+key,b[key]),('delta_'+key,b[key]-a[key])]:
                    if value.ndim==2: out.write(f'VECTORS {name} double\n')
                    else: out.write(f'SCALARS {name} double 1\nLOOKUP_TABLE default\n')
                    np.savetxt(out,value)


def main():
    p=argparse.ArgumentParser(); p.add_argument('--level',type=int,default=3,choices=range(1,6)); p.add_argument('--out',type=Path,default=Path('planetary-shell-output')); args=p.parse_args()
    args.out.mkdir(parents=True,exist_ok=True); m=mesh(args.level); a,b=solve(m),solve(m,True)
    vtk(args.out/'shell_fields.vtk',m,a,b)
    np.savez_compressed(args.out/'shell_fields.npz',vertices=m[0],faces=m[1],centers=m[7],area=m[5],**{tag+'_'+k:x for tag,d in [('base',a),('variant',b)] for k,x in d.items()})
    receipt=dict(scope='NORMALIZED_SHEET_REFERENCE_NOT_EARTH_CALIBRATION',vertices=len(m[0]),edges=len(m[2]),faces=len(m[1]),conjugate_pairs=len(a['pairs']),area=float(m[5].sum()),baseline={k:v for k,v in a.items() if np.isscalar(v)},variant={k:v for k,v in b.items() if np.isscalar(v)},physical_admission=False)
    (args.out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n'); print(json.dumps(receipt,indent=2))

if __name__=='__main__': main()
