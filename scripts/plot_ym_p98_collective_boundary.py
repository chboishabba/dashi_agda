"""Reference illustration only: exact normalized repeated Gaussian-pair fixture."""
import sys
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle
fig, ax = plt.subplots(1,2,figsize=(11.6,4.4),layout='constrained')
fig.suptitle('P.98 | Separate actual compact direct response from the reference connected response',fontweight='bold',fontsize=13)
a=ax[0];a.set(xlim=(0,10),ylim=(0,8));a.axis('off')
a.add_patch(Rectangle((.4,.8),9.2,6.3,facecolor='#eef2f7',edgecolor='#94a3b8'))
a.text(5,6.75,'Complete retained curvature range K',ha='center',fontsize=11)
a.plot([1.2,8.8],[2,2],color='#d97706',lw=3);a.plot([2.3,2.3],[1.1,6.1],color='#087e8b',lw=3)
a.text(8.7,1.45,'Surviving separator',ha='right',color='#a65c00',fontsize=10)
a.text(2.65,5.85,'Interior range P',color='#087e8b',fontsize=10)
a.add_patch(FancyArrowPatch((2.3,2),(7.2,5.2),arrowstyle='-|>',mutation_scale=18,lw=2,color='#334155'))
a.add_patch(FancyArrowPatch((2.3,2),(2.3,5.2),arrowstyle='-|>',mutation_scale=16,lw=2,color='#087e8b'))
a.add_patch(FancyArrowPatch((2.3,2),(7.2,2),arrowstyle='-|>',mutation_scale=16,lw=2,color='#d97706'))
a.plot([2.3,7.2,7.2],[5.2,5.2,2],ls=':',color='#64748b')
a.text(5.1,4.25,'direct h',rotation=30,fontsize=11,color='#334155');a.text(1.15,3.6,'removed\nPh',ha='center',fontsize=10,color='#087e8b');a.text(4.8,2.25,'signed h − Ph',ha='center',color='#a65c00',fontsize=10)
a.set_title('Integrate the complete quadratic reference first',loc='left',fontsize=11)
a=ax[1];m=2**np.arange(10);a.loglog(m,np.sqrt(21)*np.ones_like(m),lw=3,label='Exact RMS of connected derivative',color='#087e8b');a.loglog(m,np.sqrt(21*m),ls='--',lw=2,label='Triangle bound over local terms',color='#d97706');a.set(xlabel='Number of independent Gaussian pairs',ylabel='RMS (β × response)',title='Illustrative reference fixture, unit direction norm');a.grid(alpha=.2,which='both');a.legend(fontsize=9,loc='upper left');a.text(.04,.08,'Even quartic local cost; exact Gaussian moments.\nNot an interacting Yang–Mills estimate.',transform=a.transAxes,fontsize=9)
fig.savefig(sys.argv[1] if len(sys.argv)>1 else 'ym_p98_collective_boundary.png',dpi=180)
