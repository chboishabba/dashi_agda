"""Visual proof from actual cycle(4) incidence; each row must be paid once."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from check_pnp_bidi_binary_barrier_20261215 import cycle
C=cycle(4);n=len(C);fig,ax=plt.subplots(figsize=(13,5.5));fig.patch.set_facecolor('white');ax.set_xlim(-.25,17);ax.set_ylim(-.2,6.2);ax.axis('off')
colors=['#3274a1','#d58a24','#40916c']
ax.text(0,5.85,'Three exact covers, one impossible majority',fontsize=20,weight='bold',color='#172b4d')
ax.text(0,5.38,'Each of the 12 original rows must be paid exactly once. Each coloured bar is one original triple.',fontsize=11,color='#334155')
for r in range(n):ax.text(r+.45,4.82,str(r),ha='center',fontsize=10)
for t in range(3):
 y=3.85-t*.96
 for j in range(t,n,3):
  for r in C[j]:ax.add_patch(Rectangle((r+.06,y),.88,.57,color=colors[t],alpha=.72))
  # label each original triple on its first row, including wraparound
  ax.text(j+.48,y+.29,str(j),ha='center',va='center',color='white',fontsize=10,weight='bold')
 ax.text(12.15,y+.28,f'Cover {t+1}: '+str(list(range(t,n,3))),va='center',fontsize=11,color='#172b4d')
y=.95
for r in range(n):ax.add_patch(Rectangle((r+.06,y),.88,.57,facecolor='#f5f5f5',edgecolor='#b91c1c',linewidth=.8))
ax.text(12.15,y+.28,'Majority: no triple selected',va='center',fontsize=11,weight='bold',color='#b91c1c')
ax.text(0,.45,'No original triple belongs to two covers. Their coordinatewise majority is empty and pays no row.',fontsize=11,weight='bold',color='#b91c1c')
ax.text(0,.06,'Every binary Boolean clause is preserved by majority. Therefore no exact binary projection can represent all these covers.',fontsize=11,color='#334155')
fig.savefig(Path(__file__).parent/'binary-barrier.png',dpi=150,bbox_inches='tight',pad_inches=.2);plt.close(fig)
