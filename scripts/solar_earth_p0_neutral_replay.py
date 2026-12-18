"""Batch original NRLMSISE-00 C model on recovered radar row geometry.
Original source archive SHA-bound; compile locally without network or CI.
Neutral model output is empirical, not measured wind or chemistry closure.
"""
import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import zipfile
import numpy as np
from solar_earth_p0_audit_original_tables import read_parts, ART
from solar_earth_p0_atmosphere_drivers import drivers, ROOT

ARCHIVE="nrlmsise-00-cmake-master.zip"
SHA="660ea553cdde46e8dee05406059c5aad9791ea56bdaf0bef39c2227007e4efc5"
DRIVER=r"""
#include <stdio.h>
#include <math.h>
#include <string.h>
#include "nrlmsise-00.h"
int main(void) {
  long id;
  struct nrlmsise_input in;
  struct nrlmsise_flags flags;
  struct nrlmsise_output out;
  struct ap_array ap;
  int count, j;
  while (1) {
    memset(&in,0,sizeof in);
    memset(&flags,0,sizeof flags);
    memset(&out,0,sizeof out);
    count=scanf("%ld %d %d %lf %lf %lf %lf %lf %lf %lf",
      &id,&in.year,&in.doy,&in.sec,&in.alt,&in.g_lat,&in.g_long,
      &in.f107A,&in.f107,&in.ap);
    if (count==EOF) return 0;
    if (count!=10) return 2;
    for(j=0;j<7;j++) if(scanf("%lf",&ap.a[j])!=1) return 3;
    in.ap_a=&ap;
    in.lst=fmod(in.sec/3600.0+in.g_long/15.0+48.0,24.0);
    for(j=1;j<24;j++) flags.switches[j]=1;
    flags.switches[0]=0;
    flags.switches[9]=-1;
    gtd7(&in,&flags,&out);
    printf("%ld",id);
    for(j=0;j<9;j++) printf(" %.17g",out.d[j]);
    for(j=0;j<2;j++) printf(" %.17g",out.t[j]);
    printf("\n");
  }
}
"""


def inputs(art,model_root):
    raw=read_parts(art,"original"); geo=read_parts(art,"geometric")
    if set(raw)!=set(geo): raise ValueError("row coverage")
    cache={}; out=[]
    for k in sorted(raw):
        r,g=raw[k],geo[k]
        if not 100<=r["gdalt"]<=400: continue
        t=datetime.fromtimestamp((r["ut1_unix"]+r["ut2_unix"])/2,timezone.utc)
        slot=t.replace(hour=t.hour//3*3,minute=0,second=0,microsecond=0)
        if slot not in cache: cache[slot]=drivers(model_root,t)
        a=cache[slot]
        sec=t.hour*3600+t.minute*60+t.second+t.microsecond/1e6
        vals=[k,t.year,t.timetuple().tm_yday,sec,g["alt_km"],g["lat_deg"],g["lon_deg"],
              a["F107_81day_centered"],a["F107_previous_day"],a["msis_ap_array"][0],*a["msis_ap_array"]]
        if not np.isfinite(vals).all(): raise ValueError("nonfinite model input")
        out.append(vals)
    if not out: raise ValueError("empty model support")
    return out


def convert(row):
    a=np.asarray(row,float)
    if a.shape!=(11,) or not np.isfinite(a).all() or np.any(a[:9]<0) or np.any(a[9:]<=0):
        raise ValueError("neutral model output")
    # Standard gtd7 cgs output, anomalous oxygen separate from mass density.
    return [*(a[:5]*1e6),a[5]*1e3,*(a[6:9]*1e6),*a[9:]]


def run(art,model_root):
    path=model_root/ARCHIVE
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SHA: raise ValueError("MSIS source hash")
    rows=inputs(art,model_root)
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        with zipfile.ZipFile(path) as z:
            for name in ("nrlmsise-00.c","nrlmsise-00_data.c","nrlmsise-00.h"):
                entries=[x for x in z.namelist() if Path(x).name==name]
                if len(entries)!=1: raise ValueError("source archive layout")
                (d/name).write_bytes(z.read(entries[0]))
        (d/"driver.c").write_text(DRIVER)
        subprocess.run(["cc","-O2","-std=c99",str(d/"driver.c"),str(d/"nrlmsise-00.c"),
                        str(d/"nrlmsise-00_data.c"),"-lm","-o",str(d/"model")],
                       check=True,capture_output=True,timeout=90)
        inp="".join(" ".join(map(str,row))+"\n" for row in rows)
        got=subprocess.run([str(d/"model")],input=inp,text=True,capture_output=True,check=True,timeout=90)
    out=[]
    for line in got.stdout.splitlines():
        z=line.split(); out.append([int(z[0]),*convert([float(x) for x in z[1:]])])
    if [r[0] for r in out]!=[r[0] for r in rows]: raise ValueError("output row coverage")
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--artifacts",type=Path,default=ART)
    p.add_argument("--model-root",type=Path,default=ROOT)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args(); rows=run(a.artifacts,a.model_root)
    with a.out.open("x",newline="") as f:
        w=csv.writer(f)
        w.writerow(["original_row","He_m3","O_m3","N2_m3","O2_m3","Ar_m3","rho_kg_m3",
                    "H_m3","N_m3","anomalous_O_m3","Texo_K","Tneutral_K"])
        w.writerows(rows)
    print(json.dumps(dict(rows=len(rows),source_sha256=SHA,status="EMPIRICAL_NEUTRAL_MODEL",
                          physical_admission=False)))
if __name__=="__main__": main()
