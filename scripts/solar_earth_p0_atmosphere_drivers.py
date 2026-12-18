"""Original GFZ and NOAA IGRF13 replay; local checkout, no network.
No field perturbation, atmospheric model result or radar position is invented.
"""
from datetime import datetime, timezone, timedelta
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import argparse
import numpy as np

ROOT=Path("Artifacts/solar-earth-inputs-20261126")
EVENT=datetime(2017,12,18,4,tzinfo=timezone.utc)
EXPECTED={"igrf13.f":"3a3341b20c73e98ec7b8d473d325377e0562b8ed78da99f1bbf405acf1109de5",
          "Kp_ap_Ap_SN_F107_since_1932.txt":"c45005b0a928bd9bf6d7715d8504135dd025721205734afc320f9825b50c6e31"}

def authenticated(root,name):
    path=root/name
    raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=EXPECTED[name]:
        raise ValueError("source hash mismatch "+name)
    return raw.decode("ascii")

def drivers(root,stamp):
    if stamp.tzinfo is None: raise ValueError("UTC required")
    stamp=stamp.astimezone(timezone.utc)
    source=authenticated(root,"Kp_ap_Ap_SN_F107_since_1932.txt")
    rows={}
    for line in source.splitlines():
        if not re.match(r"^\d{4}\s",line): continue
        v=line.split()
        if len(v)!=28: raise ValueError("GFZ schema")
        day=datetime(*map(int,v[:3]),tzinfo=timezone.utc)
        if day in rows: raise ValueError("duplicate GFZ day")
        rows[day]=v
    day=stamp.replace(hour=0,minute=0,second=0,microsecond=0)
    f107=[float(rows[day+timedelta(days=i)][25]) for i in range(-40,41)]
    history=[]
    for i in range(20):
        t=stamp-timedelta(hours=3*i)
        d=t.replace(hour=0,minute=0,second=0,microsecond=0)
        history.append(int(rows[d][15+t.hour//3]))
    ap=int(rows[day][23])
    if min(f107)<=0 or min(history)<0 or ap<0: raise ValueError("missing GFZ drivers")
    return dict(F107_previous_day=f107[39],F107_81day_centered=float(np.mean(f107)),F107_event_day=f107[40],
                ap_history=history,msis_ap_array=[ap,*history[:4],float(np.mean(history[4:12])),float(np.mean(history[12:20]))])

def decimal_year(stamp):
    stamp=stamp.astimezone(timezone.utc)
    start=datetime(stamp.year,1,1,tzinfo=timezone.utc)
    end=datetime(stamp.year+1,1,1,tzinfo=timezone.utc)
    return stamp.year+(stamp-start)/(end-start)

# Extract original source routine, retaining its original fixed-form columns.
# Compile locally, and batch coordinates rather than launching per row.
def igrf(root,points):
    s=authenticated(root,"igrf13.f")
    m=re.search(r"(?im)^      subroutine igrf13syn\s*\(",s)
    if not m: raise ValueError("original routine absent")
    pts=np.asarray(points,float)
    if pts.ndim!=2 or pts.shape[1]!=4 or not len(pts) or not np.isfinite(pts).all() or np.any(abs(pts[:,1])>90) or np.any(pts[:,0]<1900) or np.any(pts[:,0]>2025): raise ValueError("IGRF points")
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp); (d/"igrf.f").write_text(s[m.start():])
        (d/"driver.f90").write_text("""program event
implicit none
integer :: ios
real(8) :: date,lat,lon,alt,x,y,z,f
do
  read(*,*,iostat=ios) date,lat,lon,alt
  if (ios /= 0) exit
  call igrf13syn(0,date,1,alt,90d0-lat,modulo(lon,360d0),x,y,z,f)
  write(*,'(4(ES24.15,1X))') x,y,z,f
end do
end program
""")
        subprocess.run(["gfortran","-std=legacy","-O2",str(d/"igrf.f"),str(d/"driver.f90"),"-o",str(d/"igrf")],check=True,timeout=90,capture_output=True)
        inp="".join(" ".join(map(str,p))+"\n" for p in pts)
        out=subprocess.run([str(d/"igrf")],input=inp,text=True,capture_output=True,check=True,timeout=90)
        B=np.array([[float(x) for x in row.split()] for row in out.stdout.splitlines()])
    if B.shape!=(len(pts),4) or not np.isfinite(B).all() or not np.allclose(np.linalg.norm(B[:,:3],axis=1),B[:,3],rtol=1e-6):
        raise ValueError("IGRF output mismatch")
    return B

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--root",type=Path,default=ROOT)
    p.add_argument("--reference",type=Path,required=True);p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    ref=json.loads(a.reference.read_text()); points=[[ref["date_decimal"],g["lat_deg"],g["lon_deg"],g["alt_km"]] for g in ref["grid"]]
    B=igrf(a.root,points); err=np.linalg.norm(B[:,:3]-np.array([g["B_ned_nT"] for g in ref["grid"]]),axis=1)
    a.out.write_text(json.dumps(dict(drivers=drivers(a.root,EVENT),reference_max_error_nT=float(err.max()),
                                      main_field=B.tolist(),physical_admission=False),indent=2)+"\n")
if __name__=="__main__":main()
