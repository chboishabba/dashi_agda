#!/usr/bin/env python3
"""Original Lin scenario replay and original radar density envelope inputs.
Local checkout only. No assumed source covariance or physical admission.
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from scipy.io import netcdf_file

ROOT = Path("Artifacts/solar-earth-supplemental-20261202")
RADAR = Path("eiscat-20171218/MAD6400_2017-12-18_bella_60@vhf.hdf5")
RADAR_SHA = "d62180251bf74884910831c522ada43d9bec084d3f9ca6323f67c575ee05708d"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def checked(path, sha):
    if digest(path) != sha:
        raise ValueError(f"source hash mismatch: {path}")
    return path

def lin(root):
    m = json.loads((root/"source_manifest.json").read_text())
    hashes = {x["local_file"]:x["sha256"] for x in m["sources"]}
    for name in ("Lin25_PF_fig_JH.m","Lin25_PF_fig_PF.m","PF_fig_JH.nc","PF_fig_PF.nc"):
        checked(root/name,hashes[name])
    def read(name):
        with netcdf_file(root/name,"r",mmap=False) as f:
            return {k:np.array(v.data,copy=True) for k,v in f.variables.items()}
    j,p=read("PF_fig_JH.nc"),read("PF_fig_PF.nc")
    def vec(d,k,n):
        a=d[k].reshape(-1)
        if len(a)!=n or not np.isfinite(a).all():
            raise ValueError(f"unexpected source vector {k}")
        return a
    period=[50,100,200,300,500,1000,None]
    conductance=[3,5,10,20]
    rows=lambda labels,k1,k2:[dict(scenario=x,alfven_GW=float(a),dc_poynting_native_magnitude_GW=float(b)) for x,a,b in zip(labels,vec(j,k1,len(labels)),vec(j,k2,len(labels)))]
    t=vec(p,"tplt",61); ds=vec(p,"dsfl",615)
    e,b=p["emrd_plts"],p["bphi_plts"]
    if e.shape!=(len(t),len(ds)) or b.shape!=e.shape or not np.isfinite(e).all() or not np.isfinite(b).all():
        raise ValueError("source coordinate mismatch")
    if not (np.diff(t)>0).all() or not (np.diff(ds)>0).all():
        raise ValueError("nonmonotone source geometry")
    # Original plotting units: E mV/m, B nT. Product is one signed
    # component, NOT a measured total Poynting vector or receiver flux.
    product=e*b*1e-12/(4*np.pi*1e-7)
    f=p["S_par_plt"]
    if f.shape!=p["xiplt"].shape or f.shape!=p["yiplt"].shape:
        raise ValueError("map coordinate mismatch")
    base=float(vec(p,"TPOYN",1)[0])
    return dict(status="SIMULATION_ONLY",period_s=rows(period,"PF_Tpd","JH_Tpd"),
        conductance_S=rows(conductance,"PF_Ped","JH_Ped"),
        freq_mHz=[float(vec(p,k,1)[0]) for k in ("flb","fub")],
        map_points=int(f.size),map_finite=int(np.isfinite(f).sum()),
        map_min_mW_m2=float(np.nanmin(f)),map_max_mW_m2=float(np.nanmax(f)),
        map_total_GW=base,baseline_product_difference_GW=base-float(vec(j,"PF_Tpd",7)[2]),
        time_s=t.tolist(),distance_RE=ds.tolist(),
        signed_component_time_average_W_m2=(np.trapz(product,t,axis=0)/(t[-1]-t[0])).tolist(),
        receiver_admission=False)

def radar(path, B_min_T=None):
    import h5py
    checked(path,RADAR_SHA)
    with h5py.File(path,"r") as f:
        a=f["Data/Table Layout"][:]
    names={k.lower():k for k in a.dtype.names}
    from datetime import datetime,timezone
    stamp=lambda h,m:datetime(2017,12,18,h,m,tzinfo=timezone.utc).timestamp()
    col=lambda k:a[names[k]]
    take=(col("ut1_unix")<stamp(5,30))&(col("ut2_unix")>stamp(3,15))&(col("kinst")==74)
    if not take.any(): raise ValueError("empty original window")
    # Group original integrations and beam geometry, never combine beams
    # as if they were simultaneous altitude profiles.
    groups={}
    for row in a[take]:
        get=lambda k:float(row[names[k]])
        key=tuple(get(k) for k in ("recno","ut1_unix","ut2_unix","azm","elm","hsa"))
        z,ne,dne=(get(k) for k in ("gdalt","ne","dne"))
        if np.isfinite([*key,z,ne,dne]).all() and z>=0 and ne>=0 and dne>=0:
            groups.setdefault(key,[]).append((z,ne,dne))
    profiles=[]; rejected=0
    for key,rows in sorted(groups.items()):
        q=np.array(sorted(rows))
        if len(q)<2 or not (np.diff(q[:,0])>0).all():
            rejected+=1; continue
        # Slanted LOS sampling is not a vertical column. Trapezoid is
        # a support diagnostic only, not a rigorous continuous upper bound.
        ncol=float(np.trapz(q[:,1],q[:,0]*1000))
        profiles.append(dict(key=key,points=len(q),alt_km=[float(q[0,0]),float(q[-1,0])],
            electron_density_altitude_trapezoid_m2=ncol,
            samples=q.tolist(),
            conditional_sampled_envelope_S=None if B_min_T is None else 1.602176634e-19*ncol/B_min_T))
    return dict(status="RADAR_LOS_SUPPORT_ONLY",window_rows=int(take.sum()),profiles=profiles,
        rejected_groups=rejected,field_floor_T=B_min_T,physical_admission=False,
        caveat="No vertical co-location, validated B floor, intersample envelope, electron collision or neutral wind reconstruction.")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lin-root",type=Path,default=ROOT)
    p.add_argument("--radar",type=Path,default=RADAR)
    p.add_argument("--B-min-T",type=float)
    p.add_argument("--lin-only",action="store_true")
    a=p.parse_args()
    if a.B_min_T is not None and not (np.isfinite(a.B_min_T) and a.B_min_T>0):
        p.error("B floor must be finite and positive")
    out={"lin":lin(a.lin_root)}
    if not a.lin_only: out["radar"]=radar(a.radar,a.B_min_T)
    print(json.dumps(out,allow_nan=False))
if __name__=="__main__":main()
