"""Negative control for transverse ribbon metric; no continuum claim."""
import json
import numpy as np
from solar_earth_p0_alfven_shell import mesh,ribbons,solve

def main():
    out=[]
    for level in (2,3,4,5):
        m=mesh(level); r=ribbons(m); p=r[4]; v=m[0]
        chord2=np.sum((v[p[:,0]]-v[p[:,1]])**2,axis=1)
        for metric,rr in [('area',r),('gradient',(*r[:3],r[3]/chord2,r[4]))]:
            for variant in (False,True):
                z=solve(m,rr,1.,variant)
                out.append(dict(level=level,ribbons=len(p),metric=metric,variant=variant,sheet_loss=z['sheet_loss'],line_loss=z['line_loss'],mid_power=float(z['power'][:,32].sum()),ledger=z['ledger']))
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
