"""Frequency-domain Schur acceleration of the existing global reference.
No physical source admission or local intervention optimization.
"""
import argparse,json,hashlib
from pathlib import Path
import numpy as np
from scipy.constants import c
from solar_earth_p0_integrated_trace import samples
from solar_earth_p0_vector_trace import radial,magnetic,RE
from solar_earth_p0_global_receiving import ports,herm,summarize,difference,field_atlas,save
from solar_earth_p0_causal_vector import assemble
from solar_earth_p0_global_receiving import transfer as distributed_transfer

def reduced(A,D,P,B,load=True):
    """A includes reactive response and D=Herm(A), excludes external ports.
    Schur elimination preserves boundary work. Fixed reference load only.
    """
    P=P.toarray() if hasattr(P,"toarray") else P
    B=B.toarray() if hasattr(B,"toarray") else B
    H=A+P@P.T+(B@B.T if load else 0)
    F=2*P
    X=np.linalg.solve(H,F)
    T=np.eye(P.shape[1])-P.T@X
    G=herm(X.conj().T@D@X)
    V=B.T@X
    L=herm(V.conj().T@V) if load else np.zeros_like(G)
    E=herm(np.eye(len(T))-T.conj().T@T)
    res=float(np.linalg.norm(H@X-F)/np.linalg.norm(F))
    led=float(np.linalg.norm(E-G-L))
    if max(res,led)>1e-6 or min(np.linalg.eigvalsh(G))<-1e-7:
        raise ValueError("unresolved reduced passive response")
    return dict(X=X,scattering=T,environment=G,receiver=L,admitted=E,residual=res,ledger=led)

def compare_distributed(rows,table,lmax,step,f,z):
    (S,D,J),n=assemble(rows,table,lmax,step,c)
    N=S.shape[0];P=ports(N,np.r_[0:n,2*n:3*n]);B=ports(N,np.arange(n,2*n))
    t=distributed_transfer(S,D,J,P,B,f)
    out={}
    for k in ("scattering","receiver","environment","admitted"):
        out[k]=float(np.linalg.norm(z[k]-t[k])/max(np.linalg.norm(t[k]),1e-300))
    out["boundary_trace"]=float(np.linalg.norm(z["X"]-t["X"][:3*n])/max(np.linalg.norm(t["X"][:3*n]),1e-300))
    out["distributed_states"]=N
    return out

def selftest():
    rng=np.random.default_rng(369)
    worst=0.;count=0
    for n in (3,6,12,24):
        for _ in range(8):
            F=rng.normal(size=(n,n));K=rng.normal(size=(n,n))
            A=F.T@F+np.eye(n)+1j*(K+K.T)
            q=n//3;keep=np.arange(q);drop=np.arange(q,n)
            P=np.eye(n)[:,:1];B=np.eye(n)[:,1:2] if q>1 else P
            H=A[np.ix_(keep,keep)]-A[np.ix_(keep,drop)]@np.linalg.solve(A[np.ix_(drop,drop)],A[np.ix_(drop,keep)])
            for load in (False,True):
                a=reduced(A,herm(A),P,B,load)
                b=reduced(H,herm(H),P[:q],B[:q],load)
                for k in ("scattering","receiver","environment","admitted"):
                    err=float(np.linalg.norm(a[k]-b[k]));worst=max(worst,err)
                    assert err<1e-10
                    count+=1
    print(json.dumps(dict(checks=count,max_error=worst)),flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--selftest",action="store_true")
    p.add_argument("--input",type=Path);p.add_argument("--profile",type=Path);p.add_argument("--out",type=Path)
    p.add_argument("--lmax",type=int,default=3);p.add_argument("--step",type=float,default=500.)
    p.add_argument("--nlat",type=int,default=3);p.add_argument("--nlon",type=int,default=12)
    p.add_argument("--segments",type=int,default=24)
    p.add_argument("--frequencies",type=float,nargs="+",default=[.01,.1,1.,3.,5.,7.83,10.,14.3,20.,26.,32.])
    p.add_argument("--crosscheck",action="store_true")
    a=p.parse_args()
    if a.selftest:selftest();return
    if not all((a.input,a.profile,a.out)) or min(a.lmax,a.nlat,a.nlon,a.segments)<1 or not 0<a.step<=38000 or any(not np.isfinite(f) or f<=0 for f in a.frequencies):p.error("invalid configuration")
    owners=[Path(__file__)]+[Path(__file__).with_name(x+".py") for x in ("solar_earth_p0_integrated_trace","solar_earth_p0_vector_trace","solar_earth_p0_igrf_mapping","solar_earth_p0_mapped_transport","elf_layer_ports","solar_earth_p0_global_receiving","solar_earth_p0_causal_vector")]
    cfg=dict(lmax=a.lmax,step=a.step,nlat=a.nlat,nlon=a.nlon,segments=a.segments,frequencies=a.frequencies,crosscheck=a.crosscheck,hashes={str(x):hashlib.sha256(x.read_bytes()).hexdigest() for x in owners+[a.input,a.profile]})
    out=dict(scope="REDUCED_CONDITIONAL_REFERENCE_NOT_PHYSICAL_ADMISSION",config=cfg,rows=[],physical_admission=False,physical_net="UNKNOWN",observed_source_covariance=None)
    if a.out.exists():
        old=json.loads(a.out.read_text())
        if old["config"]!=cfg:raise ValueError("checkpoint configuration differs")
        out=old
    inp=json.loads(a.input.read_text());table=np.loadtxt(a.profile,delimiter=",",skiprows=1)
    rows=samples(inp["coeffs"],a.nlat,a.nlon,a.segments)
    n=2*a.lmax*(a.lmax+2);P=ports(3*n,np.r_[0:n,2*n:3*n]);B=ports(3*n,np.arange(n,2*n))
    out.update(boundary_states=3*n,source_channels=2*n,return_labels=len(rows),max_flux_error=max(r["flux_error"] for r in rows))
    for f in a.frequencies:
        if any(r["f_Hz"]==f for r in out["rows"]):continue
        # P0.38 reference transmission-line speed c and impedance, not plasma.
        Y,_=magnetic(rows,a.lmax,2*np.pi*f*RE/c)
        row=dict(f_Hz=f,profiles={},comparisons={});sol={}
        for name,col in (("median",1),("day",2),("night",3)):
            t=table.copy();t[:,1]=table[:,col]
            try:
                A=radial(t,a.lmax,f,a.step);A[-n:,-n:]+=Y
                z=reduced(A,herm(A),P,B);sol[name]=z
                u=reduced(A,herm(A),P,B,False)
                row["profiles"][name]=dict(status="NUMERICAL_REFERENCE",loaded=summarize(z,n),unloaded=summarize(u,n),field_atlas=field_atlas(z["X"],n,a.lmax))
                if a.crosscheck and name=="median":
                    row["distributed_crosscheck"]=compare_distributed(rows,t,a.lmax,a.step,f,z)
            except (ValueError,RuntimeError,np.linalg.LinAlgError) as e:
                row["profiles"][name]=dict(status="UNRESOLVED",reason=str(e))
        for name in ("day","night"):
            if name in sol and "median" in sol:row["comparisons"][name]=difference(sol["median"],sol[name],n)
        out["rows"].append(row);save(a.out,out)
        print(json.dumps({"f_Hz":f,"profiles":{k:v["status"] for k,v in row["profiles"].items()}}),flush=True)
if __name__=="__main__":main()
