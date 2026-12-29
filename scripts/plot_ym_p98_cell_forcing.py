"""Schematic of the exact cell split and the hybrid exceptional carrier."""
import sys
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle, FancyArrowPatch

fig, ax = plt.subplots(figsize=(12, 6.6), layout='constrained')
ax.set_xlim(0, 12); ax.set_ylim(0, 6.6); ax.axis('off')
fig.suptitle('P.98 / P.408 — where the nonlinear response survives', fontsize=17, fontweight='bold')
# Actual conditional independence given one shared boundary, not a product marginal.
ax.add_patch(FancyBboxPatch((.4,4.45),11.2,.9,boxstyle='round,pad=.08',fc='#e3e8ef',ec='#475569',lw=1.4))
ax.text(6,4.9,'S: shared interacting separator — full marginal retained',ha='center',va='center',fontsize=12,fontweight='bold')
for x,label,sub,col in [(0.5,'Left mark F','local shape response','#087e8b'),(4.2,'Remote cell Xᵢ','no direct mark response','#64748b'),(7.9,'Right signed mark D','local shape response','#087e8b')]:
    ax.add_patch(FancyBboxPatch((x,2.82),3.6,1.1,boxstyle='round,pad=.06',fc='white',ec=col,lw=2))
    ax.text(x+1.8,3.51,label,ha='center',fontsize=12,fontweight='bold',color=col)
    ax.text(x+1.8,3.1,sub,ha='center',fontsize=10,color='#334155')
    ax.add_patch(FancyArrowPatch((x+1.8,3.95),(x+1.8,4.44),arrowstyle='<->',mutation_scale=14,color=col,lw=1.5))
ax.text(6,2.48,'Given S the cells are independent. Cross-cell conditional third cumulant = 0.',ha='center',fontsize=11)
ax.plot([.5,11.5],[2.15,2.15],color='#d4d4d8')
ax.text(.5,1.8,'Exceptional carrier: rough plaquettes OR generated residual flags',fontsize=12,fontweight='bold')
colors=['#d97706','#7c3aed','#d97706','#7c3aed','#7c3aed','#d97706','#d97706','#7c3aed']
for i,c in enumerate(colors):
    x=.65+i*.66
    ax.add_patch(Rectangle((x,.83),.5,.48,fc=c,ec='white'))
    if i<len(colors)-1: ax.plot([x+.5,x+.66],[1.07,1.07],color='#64748b',lw=1.3)
ax.text(.65,.5,'Alternating exceptional path (covered by the same union bound)',fontsize=9.5)
ax.add_patch(Rectangle((6.4,1.26),.25,.24,fc='#d97706'));ax.text(6.8,1.38,'Original rough factor',va='center',fontsize=10)
ax.add_patch(Rectangle((6.4,.87),.25,.24,fc='#7c3aed'));ax.text(6.8,.99,'Positive residual flag',va='center',fontsize=10)
ax.text(6.4,.53,'Long exceptional components suppressed; regular backbone not erased.',fontsize=9.2,color='#334155')
fig.savefig(sys.argv[1] if len(sys.argv)>1 else 'ym_p98_cell_forcing.png',dpi=160)
