"""Plot W107 measured refinement, frozen roots, and retained harmonic residual."""
import argparse,json
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
p=argparse.ArgumentParser();p.add_argument('--input',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
def read(name,key):
    x=json.loads((a.input/name).read_text());return x[key] if isinstance(x,dict) else x
r=read('all_sector_results.json','results');s=read('spectrum_results.json','rows');v=read('transverse_results.json','rows')
plt.rcParams.update({'font.size':10,'svg.fonttype':'none'});fig,ax=plt.subplots(1,3,figsize=(13,4.4));fig.subplots_adjust(left=.065,right=.98,bottom=.23,top=.72,wspace=.36)
fig.text(.065,.92,'W107  |  Refine the evolution, then reopen the constraint',weight='bold',fontsize=18);fig.text(.065,.85,'Three different tests: convergence of a known solution, frozen reduced spectrum, and the original harmonic receiver.',fontsize=11)
r=[q for q in r if q['k']==32];cells=np.array([q['cells'] for q in r])
for name in ('scalar','vector','tensor'):ax[0].loglog(cells,[q['metric'][name] for q in r],'o-',label=name.capitalize())
ax[0].loglog(cells,r[0]['metric']['scalar']*(8/cells)**2,'--',label='Second order');ax[0].set_xticks(cells,labels=cells);ax[0].xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter());ax[0].set(xlabel='Normal cells',ylabel='Max metric error',title='A. Manufactured solution');ax[0].legend(fontsize=8)
for n in (8,16,32):
    q=[x for x in s if x['cells']==n];ax[1].plot([str(int(x['k'])) for x in q],[x['max_real'] for x in q],'o-',label=f'{n} cells')
ax[1].axhline(.5/1.025,linestyle='--',label='Transverse limit');ax[1].set(xlabel='Tangential frequency k',ylabel='Largest real eigenvalue',title='B. Frozen reduced evolution');ax[1].legend(fontsize=8)
k=np.array([q['k'] for q in v]);scaled=np.array([abs(complex(*q['scaled_harmonic'])) for q in v]);limit=abs(complex(*v[-1]['predicted_harmonic']));ax[2].loglog(k,scaled/k,'o-',label='Raw |c/v|');ax[2].loglog(k,scaled,'s-',label='Retained k |c/v|');ax[2].axhline(limit,linestyle='--',label='Nonzero limit');ax[2].set_xticks(k,labels=[str(int(x)) for x in k]);ax[2].xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter());ax[2].set(xlabel='Tangential frequency k',ylabel='Normalized harmonic residual',title='C. Joint constraint rejection');ax[2].legend(fontsize=8)
for b in ax:b.grid(alpha=.2)
fig.text(.065,.08,'The decreasing raw constraint is not zero. After rescaling, the obstruction is retained. These are finite diagnostics, not original-source admission.',fontsize=10)
a.output.mkdir(parents=True,exist_ok=True)
for fmt in ('svg','png'):fig.savefig(a.output/('f8_w107_joint_rejection.'+fmt),dpi=160)
