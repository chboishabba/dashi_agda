"""W13.1 original G4 history -> BR336–339 Maxwell/fluid exchange.
The current is reconstructed from the field equation, not an independent
microscopic current measurement. Finite differentiation only.
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

PINS={
 'check_hopf369_br283_284_g4_coupled.py':'85199c26d74a2a6b280ff72c4b56de7eacf4149f',
 'check_hopf369_br336_339_action_boundary.py':'8e12bda0c3ca0b182d006684b96badcda293652f',
 'check_engineered_gravity_original_history_receiver.py':'0ddcf0ba76ab9d4c6c58a1e5ab8c83011400004e',
}
def pin():
    for name,want in PINS.items():
        b=Path(__file__).with_name(name).read_bytes()
        if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()!=want:
            raise ValueError(('source mismatch',name))

def derive(A,t,dx):
    # Coordinate derivatives of one captured common-clock array.
    return np.stack([np.gradient(A,t,axis=0,edge_order=2)]+[
        np.gradient(A,dx,axis=i,edge_order=2) for i in (1,2,3)],axis=4)

def run(history,output):
    import check_hopf369_br283_284_g4_coupled as original
    from check_hopf369_br336_339_action_boundary import reconstruct,characteristic
    pin()
    meta=json.loads(history.read_text());path=history.with_suffix('.npz')
    if meta['lane']!='G4' or meta['history_sha256']!=hashlib.sha256(path.read_bytes()).hexdigest():
        raise ValueError('history provenance mismatch')
    with np.load(path,allow_pickle=False) as data:
        t,g,v,U,dx=[data[x] for x in ('t','g','v','U','dx')]
    dx=float(dx)
    if len(t)<3:raise ValueError('need three actual history clocks')
    if g.shape[:4]!=U.shape[:4] or g.shape[1:4]!=(5,5,5):raise ValueError('incompatible history shape')
    T,up,F,den,margin=original.matter(g,U)
    em=np.zeros_like(T);fluid=np.zeros_like(T);Fc=np.zeros_like(T)
    I=np.linalg.inv(g)
    for idx in np.ndindex(g.shape[:-2]):
        _,Fc[idx],em[idx],fluid[idx]=reconstruct(g[idx],U[idx],F[idx],T[idx],den[idx])
    np.testing.assert_allclose(T,em+fluid,atol=2e-12,rtol=2e-12)
    Fu=I@Fc@I
    dg=derive(g,t,dx);dg[...,0,:,:]=v
    def ward(Q):
        A=den[...,None,None]*(I@Q)
        D=derive(A,t,dx)
        div=np.einsum('...aab->...b',D)
        geom=.5*den[...,None]*np.einsum('...kab,...ab->...k',dg,I@Q@I)
        return div-geom
    J=np.einsum('...aab->...b',derive(den[...,None,None]*Fu,t,dx))/den[...,None]
    dF=derive(Fc,t,dx)
    bianchi=dF+np.moveaxis(dF,(-3,-2,-1),(-1,-3,-2))+np.moveaxis(dF,(-3,-2,-1),(-2,-1,-3))
    W=ward(T);We=ward(em);Wf=ward(fluid)
    force=den[...,None]*np.einsum('...ab,...b->...a',Fc,J)
    # For div_mu F^{mu nu}=J^nu, div T_EM=F_{nu mu}J^mu
    # with this tensor convention. Retain both independently differentiated sides.
    sl=(slice(None),slice(1,-1),slice(1,-1),slice(1,-1))
    np.testing.assert_allclose(W[sl],(We+Wf)[sl],atol=1e-8,rtol=1e-8)
    result=dict(t=t,em=em,fluid=fluid,field=Fc,current=J,homogeneous_maxwell=bianchi,
        total_ward=W,em_ward=We,fluid_ward=Wf,lorentz_exchange=force,
        em_equation_defect=We-force,fluid_exchange_defect=Wf+force)
    if not all(np.isfinite(a).all() for a in result.values()):raise ValueError('nonfinite exchange')
    output.parent.mkdir(parents=True,exist_ok=True)
    tmp=output.with_suffix('.tmp')
    with tmp.open('wb') as f:np.savez_compressed(f,**result)
    tmp.replace(output)
    print('G4 actual history clocks',len(t),'primitive margin',margin,
          'central total Ward',np.max(abs(W[sl])),
          'central Maxwell residual',np.max(abs(bianchi[sl])),
          'central EM exchange defect',np.max(abs((We-force)[sl])),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('history',type=Path);p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();run(a.history,a.output)
