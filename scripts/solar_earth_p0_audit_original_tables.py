"""Independent local audit of the committed connector-derived radar tables.
Reopen original SHA-bound HDF5 and NOAA Fortran, compare without promotion.
Run from repository root. No CI, no network or assumed atmospheric state.
"""
import argparse
import csv
import json
from datetime import datetime, timezone
from pathlib import Path
import numpy as np
from solar_earth_p0_event_calibration import radar_rows
from solar_earth_p0_source_geometry import RADAR
from solar_earth_p0_whole_cut import ray, enu
from solar_earth_p0_atmosphere_drivers import igrf, decimal_year, ROOT

ART=Path("Artifacts/solar-earth-supplemental-20261202")
SITE=[69+35/60+11/3600,19+13/60+38/3600,30.]


def read_parts(root,kind):
    rows={}
    for offset in (0,2000,4000):
        with (root/f"radar_event_{kind}_rows_{offset}.csv").open(newline="") as f:
            for row in csv.DictReader(f):
                key=int(row.pop("original_row"))
                if key in rows: raise ValueError("duplicate original row")
                rows[key]={k:float(v) if v else None for k,v in row.items()}
    return rows


def audit(raw,root,model_root):
    originals=radar_rows(raw)["rows"]
    src=read_parts(root,"original"); derived=read_parts(root,"geometric")
    if set(src)!=set(derived) or set(src)!={r["original_row"] for r in originals}:
        raise ValueError("original row coverage disagreement")
    pts=[]; reference=[]; errors=[]; altitude=[]
    for r in originals:
        k=r["original_row"]; s=src[k]; g=derived[k]
        if any(r[name]!=v for name,v in s.items()):
            raise ValueError("raw field mismatch "+str(k))
        pos=ray(SITE,r,"monostatic_geodetic_slant_range",0.)
        lat,lon,h=pos["geodetic_deg_m"]
        other=np.array([g["lat_deg"],g["lon_deg"],1000*g["alt_km"]])
        errors.append(np.abs(np.array([lat,lon,h])-other))
        altitude.append(abs(pos["altitude_residual_m"]))
        t=datetime.fromtimestamp((r["ut1_unix"]+r["ut2_unix"])/2,timezone.utc)
        pts.append([decimal_year(t),lat,lon,h/1000])
        ecef=np.array([g["B_X_nT"],g["B_Y_nT"],g["B_Z_nT"]])
        east,north,up=enu(lat,lon).T@ecef
        reference.append([north,east,-up])
    B=igrf(model_root,pts)
    mismatch=np.linalg.norm(B[:,:3]-np.array(reference),axis=1)
    return dict(status="INDEPENDENT_COMPARISON_NOT_PHYSICAL_ADMISSION",
                original_rows=len(originals),all_csv_fields_equal=True,
                max_candidate_geometry_difference_deg_deg_m=np.max(errors,axis=0).tolist(),
                max_reported_altitude_residual_m=float(max(altitude)),
                max_official_igrf_difference_nT=float(mismatch.max()),
                median_official_igrf_difference_nT=float(np.median(mismatch)),
                physical_admission=False)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--radar",type=Path,default=RADAR)
    p.add_argument("--artifacts",type=Path,default=ART)
    p.add_argument("--model-root",type=Path,default=ROOT)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    a.out.write_text(json.dumps(audit(a.radar,a.artifacts,a.model_root),indent=2)+"\n")
if __name__=="__main__": main()
