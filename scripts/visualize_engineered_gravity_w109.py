"""Visualize the executed W109 comparison envelope, not a physical trajectory."""
import argparse,json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True)
r=json.loads(a.receipt.read_text())['controls']['manufactured_envelope'];rate=r['rate']
plt.rcParams.update({'svg.fonttype':'none','font.size':11})
fig,ax=plt.subplots(1,2,figsize=(12,5.3),gridspec_kw={'width_ratios':[1.35,1]});fig.subplots_adjust(left=.09,right=.96,top=.77,bottom=.19,wspace=.38)
fig.text(.09,.94,'W109  |  From local source budgets to a global error bound',fontsize=18,weight='bold',color='#19354b')
fig.text(.09,.88,'An explicit frequency-independent energy inequality replaces an unspecified Gronwall constant.',fontsize=11,color='#526477')
t=1.
for i,b in enumerate(r['bands']):
    s=np.linspace(0,b['width'],100);e=np.exp(rate*s)*b['energy_start']+np.expm1(rate*s)/rate*b['forcing_density'];ax[0].plot(t+s,e,color='#286e91',lw=2.2);ax[0].fill_between(t+s,0,e,color='#286e91',alpha=.11);ax[0].axvline(t,color='#8894a0',ls=':',lw=1);ax[0].text(t+b['width']/2,.55,f"band {i+1}\nforcing ≤ {b['forcing_density']:.0f}",ha='center',va='bottom',fontsize=10);t+=b['width']
ax[0].scatter([1,t],[r['initial_energy_upper'],r['energy_sup_upper']],color='#286e91',zorder=3);ax[0].set(xlabel='Original time t',ylabel='Energy upper envelope',title='Propagate complete time bands',ylim=(0,12));ax[0].grid(alpha=.2);ax[0].text(t-.0005,r['energy_sup_upper']+.45,f"{r['energy_sup_upper']:.3f}",ha='right',color='#286e91')
labels=['Harmonic\ngradient','Independent\nsource gap','Combined Ricci\nresidual']
vals=[r['harmonic_gradient_l2_sq_upper']**.5,r['source_gap_l2_sq_upper']**.5,r['ricci_residual_l2_sq_upper']**.5]
ax[1].bar(range(3),vals,color=['#286e91','#bc7946','#486b58'],width=.62);ax[1].set_xticks(range(3),labels);ax[1].set(ylabel='L² norm upper bound',title='Keep both physical contributions',ylim=(0,1.3));ax[1].grid(axis='y',alpha=.2)
for i,v in enumerate(vals):ax[1].text(i,v+.035,f'{v:.3f}',ha='center',fontsize=11)
fig.text(.09,.05,'Manufactured positive budgets in arbitrary fixture units. The blue curve is an upper envelope, not a solved physical trajectory.\nThe combined bound uses the minimum of global and bandwise triangle inequalities; no source or continuum admission.',fontsize=10,color='#526477')
for fmt in ('svg','png'):fig.savefig(a.output/('f8_w109_calibrated_budget.'+fmt),dpi=160)
