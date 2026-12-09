"""Visual diagnostic of the two-atom signed filter; not Wilson spectral data."""
import argparse
import numpy as np
import matplotlib.pyplot as plt

parser=argparse.ArgumentParser()
parser.add_argument('--output', default='ym_fixed_window_gram.png')
args=parser.parse_args()
qh, qs, eps, target=0.2,0.9,1e-8,0.5
delta=np.geomspace(1e-9,0.5,400)
hard=delta**2
soft=eps*(qs-qh-delta)**2
ratio=(qh*hard+qs*soft)/(hard+soft)
fig,ax=plt.subplots(figsize=(9,5.5))
fig.subplots_adjust(left=.12,right=.97,top=.88,bottom=.22)
ax.semilogx(delta,ratio,lw=2.5,label='Signed-filter relative contraction')
ax.axhline(target,ls='--',label='Proposed contraction bound 0.5')
ax.axhline(qh,ls=':',label='Dominant hard ratio 0.2')
ax.axhline(qs,ls=':',label='Hidden soft ratio 0.9')
ax.set(xlabel='Distance from exact hard-mode cancellation |δ|',ylabel='Shifted Gram / reference Gram',ylim=(0.1,1.0),title='A tiny slow spectral component survives signed time filtering')
ax.annotate('Soft component exposed',xy=(2e-7,.899),xytext=(2e-6,.78),arrowprops={'arrowstyle':'->'})
ax.annotate('Dominant hard component masks the slow mode',xy=(.002,.201),xytext=(1e-5,.34),arrowprops={'arrowstyle':'->'})
ax.grid(alpha=.2)
ax.legend(loc='center left',bbox_to_anchor=(.02,.54),fontsize=9)
fig.text(.5,.035,'Analytical comparator: soft weight 10⁻⁸; two time samples; c = (−(0.2+δ), 1).\nNot measured Yang–Mills data.',ha='center',fontsize=9)
fig.savefig(args.output,dpi=170,bbox_inches='tight',pad_inches=.18)
