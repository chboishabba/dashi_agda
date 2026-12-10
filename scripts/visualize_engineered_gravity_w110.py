"""Plot measured original bulk-only reconstruction and clock repair diagnostics."""
import argparse,json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
p=argparse.ArgumentParser();p.add_argument('--work',type=Path,required=True);a=p.parse_args();root=a.work
rows=[json.loads((root/str(c)/'diagnostic.json').read_text()) for c in (128,256,512)]
clock=json.loads((root/'clock_refinement.json').read_text());clock=clock['rows'] if isinstance(clock,dict) else clock
plt.rcParams.update({'svg.fonttype':'none','font.size':10})
fig,ax=plt.subplots(1,2,figsize=(11.5,5.3));fig.subplots_adjust(left=.095,right=.96,top=.76,bottom=.23,wspace=.4)
fig.text(.095,.93,'W110 | Actual bulk source: separate the two error scales',fontsize=17,weight='bold',color='#19354b')
fig.text(.095,.87,'Original Fourier mode 32; cutoff 40; fixed 192 ordered pairs. No wall/controller packet.',fontsize=11,color='#526477')
cells=[128,256,512];x=np.array(cells)
for key,label in [('contact_t_max','First-order time jet'),('contact_n_max','First-order normal jet'),('gauge_contact_runtime_max','Runtime gauge discrepancy')]:ax[0].loglog(x,[r[key] for r in rows],'o-',label=label)
ax[0].set_xticks(x,labels=[str(v) for v in x]);ax[0].xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter());ax[0].set(xlabel='Characteristic normal cells',ylabel='Maximum discrepancy (model units)',title='Refine original history, hold source grid fixed');ax[0].grid(alpha=.25);ax[0].legend(fontsize=9,loc='upper right')
ns=[r['source_times'] for r in clock];ax[1].semilogy(ns,[r['inner_normal'] for r in clock],'o-',label='Not-a-knot: nonzero corner defect');ax[1].set_xticks(ns);ax[1].set(xlabel='Source time samples',ylabel='Initial normal constraint velocity',title='Refine source clock, hold history fixed');ax[1].grid(alpha=.25);ax[1].legend(fontsize=9,loc='upper right');ax[1].text(.04,.06,'Mixed clamped cubic: exact zero\n(all sample values retained)',transform=ax[1].transAxes,fontsize=10,color='#28644c',bbox=dict(facecolor='white',edgecolor='#a3b8aa',boxstyle='round,pad=.3'))
fig.text(.095,.075,'The three discrepancies on the left have different units and meanings; compare refinement trends, not magnitudes.\nExact zero on the right concerns the initial derivative only, not bulk physical compatibility or continuum convergence.',fontsize=9.5,color='#526477')
for fmt in ('png','svg'):fig.savefig(root/('f8_w110_bulk_source.'+fmt),dpi=160)
