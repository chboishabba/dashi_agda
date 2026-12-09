"""Consume original source and completed response, independently differentiate wall jets."""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from scipy.interpolate import CubicSpline
from check_f8_quadratic_wall_geometry import linear,zerojet,connection_stress,coefficients

from check_engineered_gravity_endpoint_receiver_w19 import material_readout

IDS=[(i,j) for i in range(5) for j in range(i,5)]


def unpack(v):
    p=np.zeros(v.shape[:-1]+(5,5),dtype=v.dtype)
    for j,(a,b) in enumerate(IDS):p[...,a,b]=p[...,b,a]=v[...,j]
    return p


def consume(source,response,j,zero=False):
    t=response['t'];n=response['n'];k=float(response['k']);state=response['state']
    if len(t)<4 or len(n)<4 or len(state)!=len(t) or not np.array_equal(n,source['n']) or k!=source['k'][j]:
        raise ValueError('incomplete or mismatched history')
    N=len(n);size=15*N
    if state.shape!=(len(t),2*size+8):raise ValueError('missing material clock/displacement state')
    material=state[:,2*size:2*size+4];material_t=state[:,2*size+4:]
    p=unpack(state[:,:size].reshape(len(t),N,15));v=unpack(state[:,size:2*size].reshape(len(t),N,15))
    pn=CubicSpline(n,p,axis=1)(n[0],1);pnn=CubicSpline(n,p,axis=1)(n[0],2)
    ptn=CubicSpline(n,v,axis=1)(n[0],1);ptt=CubicSpline(t,v[:,0],axis=0)(t,1)
    names=[x[5:] for x in source if x.startswith('wall_')]
    if 'matter_cross' not in names:raise ValueError('missing quadratic matter connection')
    known={name:CubicSpline(source['t'],np.zeros_like(source['wall_'+name][:,j]) if zero else source['wall_'+name][:,j],axis=0)(t) for name in names}
    Tknown=CubicSpline(source['t'],np.zeros_like(source['T'][:,j]) if zero else source['T'][:,j],axis=0)(t)
    stress=response['linear_stress']+Tknown
    # T mixed in reference wall frame -> coordinate mixed tensor.
    D=np.array([np.diag([1.,s,s,s]) for s in t]);Tc=np.linalg.inv(D)@stress@D
    Tt=CubicSpline(t,Tc,axis=0)(t,1)
    out={}
    for i,s in enumerate(t):
        P=p[i,0];d=np.zeros((5,5,5),complex);dd=np.zeros((5,5,5,5),complex)
        d[0]=v[i,0];d[3]=1j*k*P;d[4]=pn[i]
        dd[0,0]=ptt[i];dd[0,3]=dd[3,0]=1j*k*d[0];dd[0,4]=dd[4,0]=ptn[i]
        dd[3,3]=-k*k*P;dd[3,4]=dd[4,3]=1j*k*d[4];dd[4,4]=pnn[i]
        lin=linear(s,(P,d,dd));tot={name:lin[name]+known[name][i] for name in lin}
        # Actual geometric second-order mixed K, not prescribed ghost rows.
        israel=tot['extrinsic']+3*Tc[i]-np.trace(Tc[i])*np.eye(4)
        b=1/s;B=np.sqrt(1+b*b);rho=B-1;pressure=-rho+b*b/(3*B)
        T0=np.diag([-rho-1]+[pressure-1]*3)
        G0=coefficients(s,zerojet(),zerojet())['intrinsic_connection'][0]
        ward=Tt[i,0]+1j*k*Tc[i,3]+connection_stress(G0,Tc[i])+connection_stress(tot['intrinsic_connection'],T0)+known['matter_cross'][i]
        row=dict(tot, israel_defect=israel,material_ward=ward,codazzi_ward_defect=tot['codazzi']+3*ward,
                 geometric_codazzi_identity=tot['codazzi']-tot['ricci_normal'],geometric_gauss_identity=tot['gauss_scalar']-tot['normal_einstein'],
                 bulk_tidal=tot['bulk_riemann_tetrad'][0,1:,0,1:],intrinsic_tidal=tot['intrinsic_riemann_tetrad'][0,1:,0,1:])
        row.update(material_readout(s,k,P,material[i],material_t[i],tot))
        for name,value in row.items():out.setdefault(name,[]).append(value)
    out={name:np.array(value) for name,value in out.items()}
    out['time_jet_defect']=CubicSpline(t,p[:,0],axis=0)(t,1)-v[:,0]
    if not all(np.isfinite(value).all() for value in out.values()):raise ValueError('nonfinite wall diagnostic')
    return out


def selftest():
    t=np.linspace(1,1.01,4);n=np.linspace(0,.125,5);k=2.
    z=linear(1.,zerojet());z['matter_cross']=np.zeros(4)
    source=dict(t=t,n=n,k=np.array([k]),T=np.zeros((len(t),1,4,4)))
    source.update({'wall_'+name:np.zeros((len(t),1)+value.shape) for name,value in z.items()})
    response=dict(t=t,n=n,k=k,state=np.zeros((len(t),2*15*len(n)+8)),linear_stress=np.zeros((len(t),4,4)))
    out=consume(source,response,0,True)
    assert all(np.max(abs(value))==0 for value in out.values())
    print('PASS complete zero-history wall geometry, Ward and tidal consumer')


def load(p):
    with np.load(p,allow_pickle=False) as f:return {k:f[k] for k in f.files}


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser();p.add_argument('--work',type=Path);p.add_argument('--mode',type=int,default=0);p.add_argument('--zero',action='store_true');p.add_argument('--output',type=Path)
    a=p.parse_args()
    if a.work is None:selftest();return
    if a.output is None:p.error('output required')
    import check_f8_original_retarded_all_sector as owner
    owner.pins();sp=a.work/'source.npz';rp=a.work/('zero_' if a.zero else 'response_')/('mode_%d.npz'%a.mode)
    s=load(sp);r=load(rp)
    if str(s['identity'])!=owner.identity(json.loads(str(s['config']))):raise ValueError('source identity mismatch')
    expected=owner.identity(dict(source=str(s['identity']),k=float(r['k']),steps=len(r['t'])-1,zero=a.zero,source_sha=sha(sp)))
    if str(r['identity'])!=expected:raise ValueError('response identity mismatch')
    out=consume(s,r,a.mode,a.zero)
    if a.zero and any(np.max(abs(v))!=0 for v in out.values()):raise ValueError('nonzero zero control')
    a.output.parent.mkdir(parents=True,exist_ok=True)
    tmp=a.output.with_suffix('.tmp')
    with tmp.open('wb') as f:np.savez_compressed(f,t=r['t'],source_sha256=sha(sp),response_sha256=sha(rp),**out)
    tmp.replace(a.output)
    print('wall geometry mode',a.mode,'clocks',len(r['t']),'Israel',np.max(abs(out['israel_defect'])),'Ward',np.max(abs(out['material_ward'])),'Codazzi',np.max(abs(out['ricci_normal'])),flush=True)

if __name__=='__main__':main()
