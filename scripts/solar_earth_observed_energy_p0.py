#!/usr/bin/env python3
"""P0: observed OMNI incident scales + conditional material economics, not receiver admission."""
import argparse
import hashlib
import json
import math
from pathlib import Path
from statistics import mean, median

SOURCE = Path("Artifacts/solar-earth-supplemental-20261202/omni_min201712.asc")
SHA256 = "d18cb7e46efff4e00e319d879de65978c5ae40fd81b034dc0a9c3ec900e47300"
MU = 4*math.pi*1e-7
RE = 6371000.
MP = 1.67262192369e-27

def summarize(values):
    return dict(min=min(values), median=median(values), max=max(values),
                mean=mean(values), observed_integral=sum(values)*60)

def replay(path=SOURCE, retain_minutes=False):
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if sha != SHA256:
        raise ValueError("Wrong original OMNI bytes")
    data = {}
    for line in raw.decode("ascii").splitlines():
        a = [float(x) for x in line.split()]
        if len(a) != 46:
            raise ValueError("Expected OMNI HRO 46-word record")
        if a[:2] != [2017,352]:
            continue
        minute = int(a[2])*60+int(a[3])
        if 150 <= minute < 360:
            if minute in data:
                raise ValueError("Duplicate minute")
            data[minute] = a
    if set(data) != set(range(150,360)):
        raise ValueError("Missing timestamp rows")
    rows, excluded = [], {}
    for minute, a in sorted(data.items()):
        b, by, bz, v, n = a[13], a[17], a[18], a[21], a[25]
        checks = {"B":0<=b<9999.99,"By":abs(by)<9999.99,
                  "Bz":abs(bz)<9999.99,"speed":0<v<99999.9,"density":0<n<999.99}
        bad = [k for k,ok in checks.items() if not ok]
        if bad:
            excluded[str(minute)] = bad
            continue
        bt = math.hypot(by,bz)
        s = ((1-bz/bt)/2)**2 if bt else 0.
        flux = .5*MP*n*1e6*(v*1000)**3
        scale = 4*math.pi*v*1000*1e-18*(7*RE)**2/MU*s
        rows.append(dict(minute_utc=minute, speed_km_s=v, density_cm3=n, B_nT=b, Bz_nT=bz,
            proton_kinetic_W_m2=flux, incident_10RE_W=flux*math.pi*(10*RE)**2,
            epsilon_total_B_W=scale*b*b, epsilon_transverse_B_W=scale*bt*bt))
    if not rows:
        raise ValueError("No joint coverage")
    stats = {k:summarize([row[k] for row in rows]) for k in rows[0] if k!="minute_utc"}
    # Only integrate powers over admitted minutes. No imputation.
    for k in stats:
        if not k.endswith("_W"):
            stats[k].pop("observed_integral")
    out=dict(status="SOURCE_PROXY_ONLY", sha256=sha, window_utc="2017-12-18T02:30/06:00",
                expected_minutes=210, valid_minutes=len(rows), excluded_minutes=excluded,
                stats=stats, material_physical_admission=False, receiver_admission=False)
    if retain_minutes: out["valid_rows"]=rows
    return out

def max_load(voc, rs, competing_g):
    """Conditional fixed-Thevenin source plus competing passive shunt.
    A conductance perturbation does not necessarily preserve source parameters in nature.
    """
    if not (math.isfinite(voc) and math.isfinite(rs) and math.isfinite(competing_g)
            and rs>0 and competing_g>=0):
        raise ValueError("invalid source")
    gl = competing_g + 1/rs
    return dict(optimal_load_S=gl, max_load_W=voc*voc/(4*rs*(1+rs*competing_g)))

def material_net(voc, rs, g0, g1, eta, cost_w):
    if not (0<=eta<=1 and math.isfinite(cost_w) and cost_w>=0):
        raise ValueError("invalid cost/efficiency")
    p0 = max_load(voc,rs,g0)["max_load_W"]
    p1 = max_load(voc,rs,g1)["max_load_W"]
    return dict(passive_W=p0, modified_W=p1, incremental_net_W=eta*(p1-p0)-cost_w)

def capture_threshold(source_w, eta, cost_w):
    if not (math.isfinite(source_w) and source_w>0 and 0<eta<=1
            and math.isfinite(cost_w) and cost_w>=0):
        raise ValueError("invalid source/efficiency/cost")
    return cost_w/(source_w*eta)

def selftest():
    for g in (0.,.25,1.,4.):
        z=max_load(10.,2.,g)
        gl=z["optimal_load_S"]
        direct=lambda l: 100*l/(1+2*(g+l))**2
        assert math.isclose(z["max_load_W"],direct(gl))
        assert direct(gl)>=direct(gl*.5) and direct(gl)>=direct(gl*2)
    assert material_net(10,2,1,1,.5,1)["incremental_net_W"]==-1
    assert material_net(10,2,1,0,.5,1)["incremental_net_W"]>0
    assert material_net(10,2,0,1,1,0)["incremental_net_W"]<0
    assert math.isclose(capture_threshold(1e9,.2,1e6),.005)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--omni",type=Path,default=SOURCE)
    p.add_argument("--selftest",action="store_true")
    args=p.parse_args()
    selftest()
    if args.selftest:
        print("conditional algebra controls PASS")
        return
    result=replay(args.omni)
    result["illustrative_incremental_capture_fraction_for_1MW_cost_eta_0p2"]={
        k:capture_threshold(result["stats"][k]["mean"],.2,1e6)
        for k in ("epsilon_total_B_W","epsilon_transverse_B_W")}
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
