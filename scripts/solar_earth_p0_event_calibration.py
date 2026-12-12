"""Original-event acquisition and calibration input producer, local execution.
No geographic or species closure inferred from radar pointing alone.
"""
import argparse, hashlib, json, urllib.request
from pathlib import Path
import numpy as np
from solar_earth_p0_source_geometry import RADAR,RADAR_SHA,checked

IMAGE_URL="https://space.fmi.fi/image/www/data_download.php?starttime=2017121802&length=240&format=text2&sample_rate=10&stations=DIK_BJN_JAN_TRO"

def acquire_image(path):
    # Original provider endpoint; retain raw response, never infer validity
    # from HTTP success. No automatic overwrite of an existing raw file.
    if path.exists(): raise FileExistsError(path)
    with urllib.request.urlopen(IMAGE_URL,timeout=60) as response:
        raw=response.read()
    if not raw or b"<html" in raw[:2048].lower(): raise ValueError("not a raw IMAGE trace")
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f: f.write(raw)
    return dict(url=IMAGE_URL,sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),
                status="RAW_UNVALIDATED",physical_admission=False)

def radar_rows(path):
    import h5py
    from datetime import datetime,timezone
    checked(path,RADAR_SHA)
    with h5py.File(path,"r") as f:
        a=f["Data/Table Layout"][:]
    names={k.lower():k for k in a.dtype.names}
    stamp=lambda h,m:datetime(2017,12,18,h,m,tzinfo=timezone.utc).timestamp()
    col=lambda k:a[names[k]]
    take=(col("ut1_unix")<stamp(5,30))&(col("ut2_unix")>stamp(3,15))&(col("kinst")==74)
    keys=("recno","ut1_unix","ut2_unix","azm","elm","hsa","range","gdalt","ne","dne","ti","dti","tr","dtr","co","dco","pm","dpm","po+","dpo+","vo","dvo","chisq","gfit")
    if not take.any(): raise ValueError("empty event")
    rows=[]
    for i in np.flatnonzero(take):
        row={}
        for k in keys:
            x=float(a[names[k]][i])
            row[k]=x if np.isfinite(x) else None
        row["original_row"]=int(i)
        # Preserve reported composition rather than choosing molecular mass.
        row["Te_K"]=row["ti"]*row["tr"] if row["ti"] is not None and row["tr"] is not None and row["ti"]>0 and row["tr"]>0 else None
        row["composition_sum"]=row["pm"]+row["po+"] if row["pm"] is not None and row["po+"] is not None else None
        row["unpaid"]=["validated scattering position and direction","IGRF B vector","neutral wind","electron collision rate","molecular ion species split","quality/error admission"]
        rows.append(row)
    return dict(status="ORIGINAL_RADAR_ROWS_UNCALIBRATED",sha256=RADAR_SHA,rows=rows,
                source_window_utc=["2017-12-18T03:15:00Z","2017-12-18T05:30:00Z"],
                physical_admission=False)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--radar",type=Path,default=RADAR)
    p.add_argument("--image",type=Path)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    out=radar_rows(a.radar)
    if a.image is not None: out["image"]=acquire_image(a.image)
    a.out.parent.mkdir(parents=True,exist_ok=True)
    tmp=a.out.with_suffix(a.out.suffix+".tmp")
    tmp.write_text(json.dumps(out,allow_nan=False))
    tmp.replace(a.out)
if __name__=="__main__": main()
