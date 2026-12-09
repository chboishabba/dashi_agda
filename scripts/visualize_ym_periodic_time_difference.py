import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

fig, (ax, bx) = plt.subplots(2, 1, figsize=(11, 7), gridspec_kw={'height_ratios':[1,1.3]}, layout='constrained')
fig.suptitle('Detecting slow physical modes without dividing the period', fontsize=17, weight='bold')
L,f,t,d = 17,2,4,3
for y, start in [(1,t),(0,t+d)]:
    ax.hlines(y,0,L,color='#738096',lw=2)
    for pos in [0,start]:
        ax.add_patch(Rectangle((pos,y-.13),f,.26,facecolor='#176b87',edgecolor='none'))
    ax.text(-.25,y, f'K({start})',ha='right',va='center',fontsize=12)
    ax.annotate('',xy=(start,y+.28),xytext=(0,y+.28),arrowprops={'arrowstyle':'<->','color':'#364152'})
    ax.text(start/2,y+.34,f'{start} steps',ha='center',fontsize=10)
ax.axvline(L/2,color='#949ba8',ls='--'); ax.text(L/2+.2,1.55,'midpoint',fontsize=10)
ax.set(xlim=(-2,L+.4),ylim=(-.6,1.8),xticks=np.arange(0,L+1),yticks=[],xlabel='Original periodic time (17 steps; stride 3 does not divide 17)')
for spine in ax.spines.values(): spine.set_visible(False)
ax.set_title('1. Subtract two genuine separated correlations; no overlapping marks',loc='left',fontsize=12)
T=np.linspace(0,18,500); s=1
for E,label,color in [(0,'Static contribution: exactly zero (not plotted on log scale)','#777777'),(.25,'Slow mode: E = 0.25','#b44e35'),(1,'Fast mode: E = 1','#176b87')]:
    if E: bx.semilogy(T,(1-np.exp(-s*E))*np.exp(-T*E),label=label,color=color,lw=2.5)
    else: bx.text(.02,.10,label,transform=bx.transAxes,ha='left',color=color,fontsize=10)
bx.set(xlabel='Additional physical time T (illustrative units)',ylabel='Positive forward difference',ylim=(1e-9,1)); bx.grid(alpha=.2); bx.legend(loc='upper right',frameon=False)
bx.set_title('2. At long periods, slow positive-energy modes decay more slowly',loc='left',fontsize=12)
from pathlib import Path
import sys
fig.savefig(Path(sys.argv[1]) if len(sys.argv) > 1 else Path('periodic_time_difference.png'),dpi=160)
