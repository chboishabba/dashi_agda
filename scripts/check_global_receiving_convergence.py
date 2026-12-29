"""Independent global quadrature/line/radial refinement on exact repository owners.
Run each configuration with global_reduced, then compare its receipt here.
This is a numerical discrepancy, not an error bound to the continuum.
"""
import argparse,json
from pathlib import Path
import numpy as np

def matrix(entry):
    return np.asarray(entry["real"])+1j*np.asarray(entry["imag"])

def compare(base,candidate):
    for k in ("lmax","frequencies"):
        if base["config"][k]!=candidate["config"][k]:raise ValueError("incompatible source frame")
    if base["source_channels"]!=candidate["source_channels"]:raise ValueError("source dimension")
    # Check common pinned owners and physical inputs, not arbitrary model changes.
    if base["config"]["hashes"]!=candidate["config"]["hashes"]:raise ValueError("different input or code")
    out=[]
    for a,b in zip(base["rows"],candidate["rows"],strict=True):
        if a["f_Hz"]!=b["f_Hz"]:raise ValueError("frequency mismatch")
        for p in ("median","day","night"):
            if any(x["profiles"][p]["status"]!="NUMERICAL_REFERENCE" for x in (a,b)):
                out.append(dict(f=a["f_Hz"],profile=p,status="UNRESOLVED"));continue
            for load in ("loaded","unloaded"):
                x,y=(z["profiles"][p][load]["matrices"] for z in (a,b))
                vals={}
                for k in ("scattering","receiver","environment","admitted"):
                    M,N=matrix(x[k]),matrix(y[k]);D=N-M
                    vals[k]=dict(relative_frobenius=float(np.linalg.norm(D)/max(np.linalg.norm(M),1e-300)),absolute_operator=float(np.linalg.norm(D,2)))
                out.append(dict(f=a["f_Hz"],profile=p,load=load,matrices=vals,status="NUMERICAL_DISCREPANCY"))
    return out

def main():
    p=argparse.ArgumentParser();p.add_argument("baseline",type=Path);p.add_argument("candidate",type=Path);p.add_argument("out",type=Path);a=p.parse_args()
    b,c=(json.loads(x.read_text()) for x in (a.baseline,a.candidate))
    out=dict(scope="REFERENCE_DISCREPANCY_NOT_CERTIFIED_CONTINUUM_BOUND",baseline=b["config"],candidate=c["config"],rows=compare(b,c),physical_admission=False)
    tmp=a.out.with_suffix(".tmp");tmp.write_text(json.dumps(out,indent=2,allow_nan=False)+"\n");tmp.replace(a.out)
if __name__=="__main__":main()
