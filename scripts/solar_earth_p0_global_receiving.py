"""Coarse global passive reference: all retained angular ports, same incidence.
No calibrated Earth source, intervention design, or physical feasibility claim.
Run from repository root; each completed frequency is atomically checkpointed.
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import splu, eigs, LinearOperator

def herm(x):
    return (x+x.conj().T)/2

def norm(x):
    return float(np.linalg.norm(x))

def ports(N, ids):
    ids=np.asarray(ids,int)
    return csr_matrix((np.ones(len(ids)),(ids,np.arange(len(ids)))),shape=(N,len(ids)))

def transfer(S,D,J,P,B,f,load=True):
    """All columns simultaneously; P power-wave ports, B fixed reference load.
    RMS phasor convention, unit reference impedances. No matched-load search.
    """
    if not np.isfinite(f) or f<=0 or min(S.diagonal())<=0:
        raise ValueError("frequency/storage")
    R=B@B.T if load else csr_matrix(S.shape)
    C=diags(1/np.sqrt(S.diagonal()))
    A=(C@(D+R+P@P.T-J+2j*np.pi*f*S)@C).tocsc()
    F=2*(C@P).toarray()
    Z=splu(A).solve(F)
    X=C@Z
    W=np.eye(P.shape[1])-P.T@X
    E=herm(X.conj().T@(D@X))
    V=B.T@X
    L=herm(V.conj().T@V) if load else np.zeros_like(E)
    admitted=herm(np.eye(len(W))-W.conj().T@W)
    residual=norm(A@Z-F)/max(norm(F),1e-300)
    ledger=norm(admitted-E-L)
    if residual>1e-7 or ledger>1e-6 or min(np.linalg.eigvalsh(E))<-1e-7 or min(np.linalg.eigvalsh(admitted))<-1e-7:
        raise ValueError(f"unresolved transfer: {residual=} {ledger=}")
    return dict(X=X,scattering=W,environment=E,receiver=L,admitted=admitted,
                residual=residual,ledger=ledger)

def bounds(G):
    # Numerical eigenvalues, not interval-certified extrema.
    e=np.linalg.eigvalsh(herm(G))
    return [float(e[0]),float(e[-1])]

def encode_matrix(x):
    return {"real":x.real.tolist(),"imag":x.imag.tolist()}

def covariance_work(matrices,C):
    """Evaluate a supplied, independently supported covariance in the same
    power-wave coordinates. No inference of covariance from scalar drivers.
    The caller owns source provenance and spectral normalization.
    """
    C=np.asarray(C,complex)
    if C.shape!=matrices["receiver"].shape or not np.isfinite(C).all():
        raise ValueError("covariance coordinates")
    scale=max(norm(C),1e-300)
    if norm(C-C.conj().T)>1e-10*scale or min(np.linalg.eigvalsh(herm(C)))<-1e-10*scale:
        raise ValueError("non-PSD covariance")
    out={k:float(np.trace(matrices[k]@C).real) for k in ("receiver","environment","admitted")}
    out["incident"]=float(np.trace(C).real)
    return out

def summarize(t,n):
    # Unit-trace isotropic incident covariance, separately on each boundary.
    # Not observed source spectra or physical watts.
    groups={"lower":slice(0,n),"upper":slice(n,2*n),"joint":slice(0,2*n)}
    out={}
    for name,sl in groups.items():
        out[name]={k:{"isotropic_fraction":float(np.trace(t[k][sl,sl]).real/len(t[k][sl,sl])),
                      "numerical_range":bounds(t[k][sl,sl])}
                   for k in ("environment","receiver","admitted")}
    out["residual"]=t["residual"];out["ledger"]=t["ledger"]
    out["matrices"]={k:encode_matrix(t[k]) for k in ("receiver","environment","admitted","scattering")}
    return out

def field_atlas(X,n,lmax):
    from solar_earth_p0_vector_trace import vector_basis, RE
    # Fixed latitude/longitude grid, not location/receiver selection.
    # Field variance from unit-trace isotropic reference covariance.
    result=[]
    for k,h in enumerate((60000.,98000.,150000.)):
        V=X[k*n:(k+1)*n]
        for lat in (-60.,-30.,0.,30.,60.):
            for lon in range(0,360,60):
                p,q=np.radians([lat,lon]);x=np.array([np.cos(p)*np.cos(q),np.cos(p)*np.sin(q),np.sin(p)])
                E=vector_basis(x,lmax)@V/(RE+h)
                result.append([h,lat,lon,float(norm(E[:,:n])/np.sqrt(n)),float(norm(E[:,n:])/np.sqrt(n))])
    return result

def poles(S,D,J,P,f,k):
    # Open reference, no receiving load. Natural poles depend on boundary termination,
    # not on incident covariance. Shift-invert returns a local subset, not completeness.
    C=diags(1/np.sqrt(S.diagonal()))
    M=(C@S@C).tocsc();K=(C@(J-D-P@P.T)@C).tocsc()
    shift=2j*np.pi*f
    fac=splu((K-shift*M).tocsc())
    op=LinearOperator(M.shape,matvec=fac.solve,dtype=np.complex128)
    v0=np.random.default_rng(369).normal(size=M.shape[0])
    val,vec=eigs(K.astype(complex),M=M.astype(complex),sigma=shift,OPinv=op,k=k,v0=v0,maxiter=300)
    out=[]
    for a,v in zip(val,vec.T):
        res=norm(K@v-a*(M@v))/max(norm(K@v)+abs(a)*norm(M@v),1e-300)
        if res>1e-6 or a.real>1e-7:
            raise ValueError("unresolved pole")
        out.append(dict(f_Hz=float(a.imag/(2*np.pi)),decay_per_s=float(-a.real),
                        Q=float(abs(a.imag)/(-2*a.real)) if a.real<0 else None,residual=res))
    return sorted(out,key=lambda a:a["f_Hz"])

def difference(a,b,n):
    # Same exogenous incidence in both arms; no covariance switching.
    G=herm(b["receiver"]-a["receiver"])
    return {name:{"isotropic_delta":float(np.trace(G[s,s]).real/len(G[s,s])),
                  "numerical_delta_range":bounds(G[s,s])}
            for name,s in (("lower",slice(0,n)),("upper",slice(n,2*n)),("joint",slice(0,2*n)))}

def selftest():
    # Scalar passive analytic controls, independent of Earth.
    P=B=ports(1,[0]); S=csr_matrix([[1.]]); J=csr_matrix((1,1))
    for d in (0.,.5,2.):
        D=csr_matrix([[d]])
        for f in (.01,1.,3.):
            a=transfer(S,D,J,P,B,f)
            expected=4/((d+2)**2+(2*np.pi*f)**2)
            assert np.isclose(a["receiver"][0,0],expected)
            assert np.isclose(a["environment"][0,0],d*expected)
            assert np.isclose(a["admitted"][0,0],(1+d)*expected)
            b=transfer(S,D,J,P,B,f,False)
            assert np.all(b["receiver"]==0)
    # Noncommuting two-coordinate passive reference; verify full matrix identity.
    S=csr_matrix([[2.,.1],[.1,1.]])
    D=csr_matrix([[.3,.1],[.1,.2]])
    J=csr_matrix([[0.,-1.],[1.,0.]])
    P=ports(2,[0,1]); B=ports(2,[1])
    a=transfer(S,D,J,P,B,.5)
    assert bounds(a["receiver"])[1]<=1+1e-8
    assert difference(a,a,1)["joint"]["numerical_delta_range"]==[0.,0.]
    C=np.array([[1.,.3j],[-.3j,2.]])
    w=covariance_work(a,C)
    assert np.isclose(w["receiver"]+w["environment"],w["admitted"])
    assert w["admitted"]<=w["incident"]+1e-8
    print("40 scalar/matrix assertions PASS",flush=True)

def save(p,data):
    p.parent.mkdir(parents=True,exist_ok=True)
    tmp=p.with_suffix(p.suffix+".tmp")
    tmp.write_text(json.dumps(data,indent=2,allow_nan=False)+"\n");tmp.replace(p)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--selftest",action="store_true")
    p.add_argument("--input",type=Path);p.add_argument("--profile",type=Path);p.add_argument("--out",type=Path)
    p.add_argument("--lmax",type=int,default=2);p.add_argument("--step",type=float,default=2000.)
    p.add_argument("--segments",type=int,default=24);p.add_argument("--nlat",type=int,default=3)
    p.add_argument("--nlon",type=int,default=12)
    p.add_argument("--frequencies",nargs="+",type=float,default=[.01,.1,1.,5.,7.83,10.,14.3,20.,26.,32.])
    p.add_argument("--pole-count",type=int,default=0)
    a=p.parse_args()
    if a.selftest: selftest();return
    if not all((a.input,a.profile,a.out)) or min(a.lmax,a.segments,a.nlat,a.nlon)<1 or a.step<=0 or a.step>38000 or a.pole_count<0:
        p.error("input/profile/out and positive resolution required")
    from solar_earth_p0_causal_vector import assemble,flight_profile,SPEED_CEILING_M_S
    from solar_earth_p0_integrated_trace import samples
    hashes={str(x):hashlib.sha256(x.read_bytes()).hexdigest() for x in (a.input,a.profile)}
    owners=[Path(__file__),Path(__file__).with_name("solar_earth_p0_causal_vector.py"),
            Path(__file__).with_name("solar_earth_p0_integrated_trace.py"),
            Path(__file__).with_name("solar_earth_p0_vector_trace.py")]
    owners.extend(Path(__file__).with_name(name) for name in ("solar_earth_p0_igrf_mapping.py","solar_earth_p0_mapped_transport.py","elf_layer_ports.py"))
    hashes.update({str(x.name):hashlib.sha256(x.read_bytes()).hexdigest() for x in owners})
    config=dict(hashes=hashes,lmax=a.lmax,step=a.step,segments=a.segments,nlat=a.nlat,nlon=a.nlon,
                frequencies=a.frequencies,pole_count=a.pole_count)
    data=dict(scope="CONDITIONAL_REFERENCE_NOT_PHYSICAL_ADMISSION",config=config,rows=[],
              physical_admission=False,physical_net="UNKNOWN",observed_source_covariance=None,
              costs_and_restoration=None,field_columns=["height_m","latitude_deg","longitude_deg","lower_E_rms_per_sqrt_reference_W","upper_E_rms_per_sqrt_reference_W"],
              limitations=["restricted IGRF return band","PEC ground","near-vacuum 98–150 km",
              "reference c line speed and impedance","unit artificial source and receiver ports",
              "no observed external wave covariance or reachability","no full restored cycle"])
    if a.out.exists():
        old=json.loads(a.out.read_text())
        if old["config"]!=config: raise ValueError("checkpoint configuration differs")
        data=old
    inp=json.loads(a.input.read_text());table=np.loadtxt(a.profile,delimiter=",",skiprows=1)
    rows=samples(inp["coeffs"] if isinstance(inp,dict) else inp,a.nlat,a.nlon,a.segments)
    _,times=flight_profile(rows,SPEED_CEILING_M_S)
    data["flight_time_range_s"]=[float(times.sum(1).min()),float(times.sum(1).max())]
    # Whole-profile published alternatives, NOT localized intervention or
    # observed day/night assignment. No optimization or fabricated source.
    models={}
    for name,col in (("median",1),("day",2),("night",3)):
        t=table.copy();t[:,1]=table[:,col]
        (S,D,J),n=assemble(rows,t,a.lmax,a.step)
        N=S.shape[0];P=ports(N,np.r_[0:n,2*n:3*n]);B=ports(N,np.arange(n,2*n))
        models[name]=(S,D,J,P,B)
    data.update(states=N,angular_channels_per_boundary=n,return_labels=len(rows))
    for f in a.frequencies:
        if any(row["f_Hz"]==f for row in data["rows"]):continue
        row=dict(f_Hz=f,profiles={},comparisons={}); sol={}
        for name,(S,D,J,P,B) in models.items():
            try:
                z=transfer(S,D,J,P,B,f);sol[name]=z
                unloaded=transfer(S,D,J,P,B,f,False)
                row["profiles"][name]=dict(status="NUMERICAL_REFERENCE",loaded=summarize(z,n),
                    unloaded=summarize(unloaded,n),field_atlas=field_atlas(z["X"],n,a.lmax))
            except (ValueError,RuntimeError) as e:
                row["profiles"][name]=dict(status="UNRESOLVED",reason=str(e))
        if "median" in sol:
            for name in ("day","night"):
                if name in sol:row["comparisons"][name]=difference(sol["median"],sol[name],n)
        if a.pole_count:
            try:row["median_open_poles"]=poles(*models["median"][:4],f,a.pole_count)
            except (ValueError,RuntimeError) as e:row["pole_status"]="UNRESOLVED: "+str(e)
        data["rows"].append(row);save(a.out,data)
        print(json.dumps({"f_Hz":f,"profiles":{k:v["status"] for k,v in row["profiles"].items()}}),flush=True)

if __name__=="__main__": main()
