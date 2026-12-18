"""Boundary sensitivity and published-data comparison; no fitted parameters."""
import json,sys
from pathlib import Path
import numpy as np
from solar_earth_p0_elf_profile import column,solve,fields,reference,R,c

def main(root):
    table=np.loadtxt(root/'profile.csv',delimiter=',',skiprows=1); rec=json.loads((root/'receipt.json').read_text()); rows=[]
    for kind in ('median','day','night'):
        for f in (7.83,76.,82.):
            for top in (98000.,110000.,150000.):
                for ground in (None,.001,.01,.1):
                    col=column(table,kind,250.,top);s=solve(f,col,ground);q=fields(f,s,col,ground);nu=np.sqrt(.25+(2*np.pi*f*R/c*s)**2)-.5
                    rows.append(dict(kind=kind,f=f,top=top,ground=ground,s=[s.real,s.imag],alpha=float(-20/np.log(10)*nu.imag/R*1e6),relative_ledger=q['relative_ledger']))
    comparison=[]
    for f,targets in [(76.,[1.17,1.31,1.02]),(82.,[1.25,1.38,1.08])]:
        for kind,target in zip(('median','day','night'),targets):
            r=next(r for r in rec['rows'] if r['kind']==kind and r['f']==f and r['step']==250.);a=r['alpha_db_per_1000km'];comparison.append(dict(kind=kind,f=f,computed=a,published=target,relative_error=a/target-1,pass_5pct=abs(a/target-1)<=.05))
    out=dict(scope='BOUNDARY_SENSITIVITY_NOT_EVENT_CALIBRATION',rows=rows,comparison=comparison,physical_admission=False);(root/'boundary.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(comparison,indent=2))
    for k in ('median','day','night'):
        a=[x for x in rows if x['kind']==k and x['f']==76.];print(k,'76Hz alpha range',min(x['alpha'] for x in a),max(x['alpha'] for x in a))
    print('max ledger',max(r['relative_ledger'] for r in rows))
if __name__=='__main__':main(Path(sys.argv[1]))
