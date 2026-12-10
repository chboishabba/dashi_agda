"""Visual explanation of the W108 energy and measured cell budget controls."""
import argparse,json
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True)
r=json.loads(a.receipt.read_text())['controls'];plt.rcParams.update({'svg.fonttype':'none','font.size':10})
fig,ax=plt.subplots(1,2,figsize=(12,5.6));fig.subplots_adjust(top=.72,bottom=.19,left=.08,right=.96,wspace=.42)
fig.text(.08,.95,'W108 | Retain signed wall work; bound the entire source cell',fontsize=17,weight='bold',color='#16354c')
fig.text(.08,.875,'Boundary correction:  −Re(uₜ* g) + d Re(u* g)/dt = Re(u* gₜ)',fontsize=13,color='#16354c')
fig.text(.08,.815,'No second time derivative of g or k²g lifting term. The original Robin condition remains unchanged.',fontsize=10,color='#45566a')
x=np.linspace(0,1,301);b=np.array([.86,1.04,1.04,.86]);y=b[0]*(1-x)**3+3*b[1]*x*(1-x)**2+3*b[2]*x*x*(1-x)+b[3]*x**3
ax[0].axhspan(min(b),max(b),color='#a3b9cf',alpha=.28,label='Full-cell Bernstein enclosure');ax[0].plot(x,y,color='#1b6887',lw=2,label='Illustrative cubic');ax[0].plot([0,1],[y[0],y[-1]],'o',color='#ad5b28',label='Knot samples');ax[0].plot(np.linspace(0,1,4),b,'--s',ms=4,color='#617e93',label='Bernstein control values');ax[0].set(xlabel='Normalized position in one cell',ylabel='Illustrative source value',title='Knot checks miss interior peaks');ax[0].legend(fontsize=8,loc='lower center');ax[0].set_ylim(.78,1.10);ax[0].grid(alpha=.2)
keys=['forcing_l2_sq','physical_source_l2_sq','robin_l2_sq','robin_t_l2_sq'];labels=['Bulk forcing','Physical\nsource gap','Robin forcing','Robin derivative'];vals=[100*r['refined_budget'][k]/r['coarse_budget'][k] for k in keys];ax[1].barh(labels,vals,color='#2b8175');ax[1].axvline(100,color='#667684',ls='--',label='Original cell bound');ax[1].set(xlim=(0,115),xlabel='Refined / original bound (%)',title='Same cell, four subcells (100% = original)' );ax[1].invert_yaxis();ax[1].grid(axis='x',alpha=.2)
for i,v in enumerate(vals):ax[1].text(v+2,i,f'{v:.1f}%',va='center',fontsize=9)
fig.text(.08,.055,'Right: executed artificial complex-source fixture, squared-norm upper bounds. Not a physical source measurement.',fontsize=10,color='#45566a')
for ext in ('png','svg'):fig.savefig(a.output/('f8_w108_cell_budget.'+ext),dpi=150)
