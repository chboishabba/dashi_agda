"""Visualize conditional reference reweighting versus a genuine retained tilt."""
import sys
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter

fig, ax = plt.subplots(1, 2, figsize=(12, 4.7), layout='constrained')
fig.suptitle('P.408 | Reference-fibre reweighting versus retained-law reweighting', fontsize=15, fontweight='bold')
w = np.logspace(-12, 12, 301)
delta = .1
p = .5
# H=1 likelihood multipliers conditioned on B=1 and B=0.
a = (1-delta)+(1+delta)*w
b = (1+delta)+(1-delta)*w
q = p*a/(p*a+(1-p)*b)
tau = delta/(1+np.sqrt(1-delta**2))
ax[0].axhspan(p-tau,p+tau,alpha=.14,label='uniform TV envelope')
ax[0].semilogx(w,q,lw=2.5,label='marked probability after tilt')
ax[0].axhline(p,ls='--',color='0.4',label='original marked probability')
ax[0].set(xlabel='Relative positive reference weight',ylabel='Probability of marked bit = 1',ylim=(0,1),title='1. Same untouched fibre: bounded change')
ax[0].legend(loc='lower right',fontsize=9)
ax[1].semilogx(w,w/(1+w),lw=2.5,label='marked probability after retained tilt')
ax[1].axhline(.5,ls='--',color='0.4',label='original marked probability')
ax[1].set(xlabel='Relative weight of untouched state',ylabel='Probability of marked bit = 1',ylim=(0,1),title='2. Changed untouched marginal: no such bound')
ax[1].legend(loc='lower right',fontsize=9)
for a in ax:
    a.yaxis.set_major_formatter(PercentFormatter(1))
    a.grid(alpha=.2)
fig.savefig(sys.argv[1] if len(sys.argv)>1 else 'ym_p408_reference_fibre_tilt.png',dpi=180)
