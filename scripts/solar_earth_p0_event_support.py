"""Source-owned 2017 common event partition; no interpolation or source cap.
Reuse SHA-checked OMNI replay and original extracted radar receipt.
The radar receipt is not an independently repeated HDF5 execution.
"""
import argparse,hashlib,json,math
from pathlib import Path
from datetime import datetime,timezone
from solar_earth_observed_energy_p0 import replay,SOURCE
from solar_earth_p0_source_geometry import ROOT

RADAR=ROOT/"radar_event_support_uncertainty_20261203.json"
REFERENCE=ROOT/"event_joint_support_20171218_20261204.json"
ORIGIN=datetime(2017,12,18,tzinfo=timezone.utc).timestamp()
START=ORIGIN+195*60;END=ORIGIN+330*60

def union(intervals):
    out=[]
    for a,b in sorted(intervals):
        if not all(map(math.isfinite,(a,b))) or not a<b:raise ValueError("invalid interval")
        if out and a<=out[-1][1]:out[-1][1]=max(out[-1][1],b)
        else:out.append([a,b])
    return out

def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def run(omni=SOURCE,radar=RADAR):
    raw=radar.read_bytes()
    if git_blob(raw)!="c2dafd70003c31b7ae73463dd1e39bc98c063cd3":
        raise ValueError("radar support receipt changed")
    receipt=json.loads(raw);rows=receipt["integrations_table"]
    if len({r["recno"] for r in rows})!=len(rows):raise ValueError("duplicate integration")
    support=union([(max(START,r["ut1_unix"]),min(END,r["ut2_unix"])) for r in rows
                   if r["ut1_unix"]<END and r["ut2_unix"]>START and r["selected_rows"]>0])
    v={x["minute_utc"]:x for x in replay(omni,retain_minutes=True)["valid_rows"]}
    names=("incident_10RE","epsilon_total_B","epsilon_transverse_B")
    total=dict.fromkeys([k+"_J" for k in names],0.)
    valid=joint=0.;partition=[]
    for m in range(195,330):
        a=ORIGIN+m*60;b=a+60
        points=sorted({a,b,*[z for i in support for z in i if a<z<b]})
        for lo,hi in zip(points,points[1:]):
            on=any(l<=lo and hi<=u for l,u in support)
            h=hi-lo;ok=m in v
            valid+=h if ok else 0.;joint+=h if ok and on else 0.
            if ok and on:
                for k in names:total[k+"_J"]+=h*v[m][k+"_W"]
            partition.append(dict(start=lo,end=hi,omni_valid=ok,radar_observed=on,
                                  joint=bool(ok and on),receiver_source_covariance=None))
    return dict(scope="ORIGINAL_OMNI_AND_EXTRACTED_RADAR_TIME_SUPPORT",event_seconds=END-START,
                radar_union_intervals=support,radar_seconds=sum(b-a for a,b in support),
                valid_omni_seconds=valid,joint_seconds=joint,**total,partition=partition,
                source_covariance=None,physical_admission=False)

def main():
    p=argparse.ArgumentParser();p.add_argument("--omni",type=Path,default=SOURCE);p.add_argument("--radar",type=Path,default=RADAR)
    p.add_argument("--reference",type=Path,default=REFERENCE);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
    result=run(a.omni,a.radar);expected=json.loads(a.reference.read_text())
    for k,x in expected["totals"].items():
        if not math.isclose(result[k],x,rel_tol=1e-12,abs_tol=1e-6):raise ValueError("connector/native discrepancy "+k)
    result["connector_replay_agreement"]=True
    tmp=a.out.with_suffix(".tmp");tmp.write_text(json.dumps(result,indent=2)+"\n");tmp.replace(a.out)
if __name__=="__main__":main()
