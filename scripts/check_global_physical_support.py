"""Native replay of conditional physical-support audit. No physical admission."""
import argparse,json,time,hashlib
from pathlib import Path
import numpy as np
from solar_earth_p0_igrf_mapping import coefficients,field
from solar_earth_p0_integrated_trace import samples
from solar_earth_p0_physical_support import audit
from solar_earth_p0_global_receiving import save

def main():
    p=argparse.ArgumentParser();p.add_argument("input",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--nlat",type=int,default=12);p.add_argument("--nlon",type=int,default=48);p.add_argument("--segments",type=int,default=96)
    a=p.parse_args();t=time.monotonic()
    inp=json.loads(a.input.read_text());coeff=inp["coeffs"];g,h=coefficients(coeff)
    cfg=dict(input_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest(),nlat=a.nlat,nlon=a.nlon,segments=a.segments)
    fs=[.01,.1,1.,3.,5.,7.83,10.,14.3,20.,26.,32.]
    rec=dict(scope="CONDITIONAL_PARTIAL_CLIMATOLOGY_NOT_EVENT_PHYSICAL_ADMISSION",config=cfg,rows=[],physical_admission=False,frequencies_Hz=fs)
    if a.out.exists():
        old=json.loads(a.out.read_text())
        if old["config"]!=cfg:raise ValueError("checkpoint config")
        rec=old
    rows=samples(coeff,a.nlat,a.nlon,a.segments)
    for i,row in enumerate(rows):
        if i<len(rec["rows"]):continue
        mid=(row["xyz"][:-1]+row["xyz"][1:])/2
        b=np.array([field(x,g,h) for x in mid])
        rec["rows"].append(audit(row["xyz"],row["ds"],b,fs))
        if (i+1)%48==0:save(a.out,rec);print("paths",i+1,flush=True)
    rec["elapsed_s_this_invocation"]=time.monotonic()-t
    rec["complete"]=True;save(a.out,rec)
if __name__=="__main__":main()
