"""Draw the exact seam-avoidance construction; optional output filename."""
import sys
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

fig, ax = plt.subplots(1,2,figsize=(12,4.4),layout='constrained',gridspec_kw={'width_ratios':[1.5,1]})
fig.suptitle('P.408 · Exact seam avoidance, without discarding physical marks',fontsize=15,fontweight='bold')
a=ax[0]; a.set_title('1. Choose a separator that misses both marks',loc='left',fontsize=12)
for row, o in enumerate((0,1,2)):
    y=2-row
    for i in range(8):
        a.add_patch(Rectangle((i-.43,y-.29),.86,.58,facecolor='#f0f2f5',edgecolor='white'))
    for i in (o,o+4):
        a.add_patch(Rectangle((i-.43,y-.29),.86,.58,facecolor='#64748b'))
    for i,c in [(0,'#2563eb'),(5,'#d97706')]:
        a.scatter(i,y,s=150,c=c,edgecolor='white',linewidth=1.5,zorder=3)
    a.text(7.65,y,('Hits blue','Hits orange','Misses both')[row],va='center',fontsize=10,color='#166534' if row==2 else '#374151')
a.set_yticks([2,1,0],['Offset 0','Offset 1','Offset 2']);a.set_xticks(range(8));a.set_xlabel('Original lattice coordinate (periodic)');a.set_xlim(-.6,9.35);a.set_ylim(-.7,2.65)
a.text(-.4,-.55,'Blue and orange: source marks. Grey: retained links.',fontsize=9)
for sp in a.spines.values():sp.set_visible(False)
a=ax[1]; a.set_title('2. Retain every signed pair',loc='left',fontsize=12)
M=[[1,2],[2,0]]
a.imshow(M,cmap='Blues',vmin=0,vmax=3,extent=(-.5,1.5,1.5,-.5))
for i in range(2):
    for j in range(2):a.text(j,i,f'Use offset {M[i][j]}',ha='center',va='center',fontsize=11,color='#172554')
a.set_xticks([0,1],['Right site 4','Right site 5']);a.set_yticks([0,1],['Left site 0','Left site 1']);a.tick_params(length=0)
a.set_xlabel('Each pair uses its own exact conditional means.\nSum all four pairings with their original coefficients.',labelpad=12,fontsize=10)
fig.savefig(sys.argv[1] if len(sys.argv)>1 else 'ym_p408_seam_free.png',dpi=180)
