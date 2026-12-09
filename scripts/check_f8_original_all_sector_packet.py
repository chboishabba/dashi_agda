"""Original short-slab finite-band Ricci packets: zero and nonzero Fourier charts.
Not the full retarded second-order metric, moving Israel or native t=12 history.
"""
import argparse
import hashlib
import json
import time
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre
from scipy.interpolate import CubicSpline
from check_f8_characteristic_history import coefficient,evolve
from check_f8_actual_pair_sample import transform
from check_f8_full_pair_source import ordered,jets,split,eta

PINS={
    'check_f8_characteristic_history.py':'f559bc7906e3e70156f45aec4dd7e15c9cdd3595',
    'check_f8_actual_pair_sample.py':'5bb7677bd208281153418c64441cddcd7b04fa66',
    'check_f8_full_pair_source.py':'647269cb54d332f8e021eedeb2f5965088e64198',
}


def pin():
    for name,want in PINS.items():
        raw=Path(__file__).with_name(name).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(raw)).encode()+bytes([0])+raw).hexdigest()==want,name


def chart(raw,z,k):
    # Keep antisymmetric and pair-quadrature discrepancy outside the symmetric
    # physical source chart. The packet can reconstruct raw, not only its TT part.
    Q=(raw+raw.T)/2;skew=(raw-raw.T)/2;F=-Q
    base=[0,4,1] if k else [0,4];trans=[2,3] if k else [1,2,3]
    B=F[np.ix_(base,base)];V=F[np.ix_(base,trans)];H=F[np.ix_(trans,trans)]
    tr=np.trace(H)/len(trans);stf=H-tr*np.eye(len(trans))
    reconstructed=np.zeros_like(F)
    if k:
        S,p,J=split(Q,np.array([k,0.,0.]),z)
        B2=S-2*p*eta[np.ix_(base,base)]/z**2
        V2=-z**3/2*eta[np.ix_(base,base)]@J
        H2=stf+p*np.eye(2)/z**2
        physical=dict(scalar=S,perp=p,vector=J,TT=stf)
    else:
        B2,V2,H2=B,V,stf+tr*np.eye(3)
        physical=dict(base=B,spatial_trace=tr,base_spatial=V,spatial_STF=stf)
    reconstructed[np.ix_(base,base)]=B2;reconstructed[np.ix_(base,trans)]=V2
    reconstructed[np.ix_(trans,base)]=V2.T;reconstructed[np.ix_(trans,trans)]=H2
    err=float(np.max(abs(-reconstructed+skew-raw)))
    assert err<=1e-12*max(1e-30,np.max(abs(raw)))
    return dict(raw=raw,skew=skew,physical=physical,inverse_error=err)


def sample(t,n,cutoff,nodes,histories,cells,kout):
    # Same physical Q, same right-handed frame for both output charts.
    u=np.array([1.,2.,3.]);u/=np.linalg.norm(u);v=np.cross(u,[0.,0.,1.]);v/=np.linalg.norm(v)
    R=np.column_stack((u,v,np.cross(u,v)));Q=R.T@np.diag([0.,1.,-1.])@R
    kh=cutoff*(1-np.cos(np.linspace(0,np.pi,histories)))/2
    gn=evolve(kh,np.ones_like(kh),cells,t,sample_n=n)[-1]
    interp=CubicSpline(kh,gn,axis=0);a,w=roots_legendre(nodes);ps=cutoff*(a+1)/2;pw=w*cutoff/2
    phi=2*np.pi*np.arange(16)/16;I=np.eye(3)
    def E(p):
        P=I-np.outer(p,p)/(p@p);return P@Q@P-P*np.trace(P@Q)/2
    def get(p):return transform(t,n,interp(p)*coefficient(np.array([p]))[0])
    def terms(k):
        if k==0:
            mu,mw=roots_legendre(8)
            for p,wp in zip(ps,pw):
                z,gp=get(p)
                for c,wc in zip(mu,mw):
                    r=p*np.sqrt(1-c*c)
                    for ph in phi:
                        P=np.array([p*c,r*np.cos(ph),r*np.sin(ph)])
                        yield z,P,-P,gp,gp,wp*p*p*wc/(4*np.pi**2*len(phi))
        else:
            for p,wp in zip(ps,pw):
                lo=abs(k-p);hi=min(k+p,cutoff)
                if hi<=lo:continue
                z,gp=get(p)
                for q,wq in zip(lo+(hi-lo)*(a+1)/2,(hi-lo)*w/2):
                    _,gq=get(q);c=(k*k+p*p-q*q)/(2*k*p);r=p*np.sqrt(max(0.,1-c*c))
                    for ph in phi:
                        P=np.array([p*c,r*np.cos(ph),r*np.sin(ph)])
                        yield z,P,np.array([k,0.,0.])-P,gp,gq,wp*wq*p*q/(4*np.pi**2*k*len(phi))
    out=[]
    for k in (0.,kout):
        raw=np.zeros((5,5),complex);swapped=raw.copy();negative=raw.copy();count=0
        for z,p,q,gp,gq,weight in terms(k):
            P,Qj=jets(p,E(p),*gp),jets(q,E(q),*gq)
            raw+=weight*ordered(P,Qj,z);swapped+=weight*ordered(Qj,P,z)
            negative+=weight*ordered(jets(-p,E(p),*gp),jets(-q,E(q),*gq),z);count+=1
        assert count and np.isfinite(raw).all() and np.max(abs(raw))>0
        assert np.max(abs(negative-raw.conj()))<1e-12*np.max(abs(raw))
        # Exchange-symmetrized quadrature of the same ordered integral. Retain
        # difference from direct quadrature as signed numerical discrepancy.
        avg=(raw+swapped)/2;packet=chart(avg,z,k)
        packet.update(k=k,z=z,ordered_raw=raw,ordered_swapped=swapped,exchange_residual=(raw-swapped)/2,negative_k=negative,terms=count)
        out.append(packet)
    return dict(t=t,n=n,frame=R,kh=kh,GN_jets=gn,packets=out)


def encode(o):
    if isinstance(o,np.ndarray):return dict(real=o.real.tolist(),imag=o.imag.tolist()) if np.iscomplexobj(o) else o.tolist()
    if isinstance(o,(complex,np.complexfloating)):return dict(real=float(o.real),imag=float(o.imag))
    if isinstance(o,np.generic):return o.item()
    raise TypeError(type(o))


def main():
    p=argparse.ArgumentParser();p.add_argument('--cutoff',type=float,default=80.);p.add_argument('--nodes',type=int,default=4);p.add_argument('--histories',type=int,default=12);p.add_argument('--cells',type=int,default=256);p.add_argument('--kout',type=float,default=30.);p.add_argument('--output',type=Path);a=p.parse_args()
    if not 0<a.kout<a.cutoff or a.nodes<2 or a.histories<4 or a.cells<32:p.error('invalid finite-band comparator')
    pin();rows=[];start=time.monotonic();points=[(1.025,.01),(1.035,.015),(1.035,.02)]
    for i,(t,n) in enumerate(points):
        row=sample(t,n,a.cutoff,a.nodes,a.histories,a.cells,a.kout);rows.append(row)
        for r in row['packets']:
            print('source',t,n,r['k'],'terms',r['terms'],'norm',format(np.linalg.norm(r['raw']),'.9g'),'inverse',format(r['inverse_error'],'.3g'),'exchange',format(np.linalg.norm(r['exchange_residual']),'.9g'),flush=True)
        if a.output:
            result=dict(config=dict(cutoff=a.cutoff,nodes=a.nodes,histories=a.histories,cells=a.cells,kout=a.kout),source_git_blobs=PINS,rows=rows,scope='finite-band original-source short slab samples; no full history, boundary, physical metric or receiver convergence')
            tmp=a.output.with_suffix('.tmp');tmp.write_text(json.dumps(result,default=encode,allow_nan=False)+'\n');tmp.replace(a.output)
    print('PASS original all-sector source packet samples, independent zero chart and signed inverse; retarded metric OPEN',flush=True)

if __name__=='__main__':main()
