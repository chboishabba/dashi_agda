"""Geometry of the private-link proof and the exact invariant tensor split."""
import sys
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, FancyArrowPatch

fig, axes=plt.subplots(1,2,figsize=(12,5.0),layout='constrained')
fig.suptitle('Actual compact Wilson law | holonomy coercivity and its neutral boundary',fontweight='bold',fontsize=13)
a=axes[0];a.set_aspect('equal');a.set(xlim=(-.7,9.8),ylim=(-.9,10.5));a.axis('off')
for i in range(10):
    a.plot([i,i],[0,9],color='#cbd5e1',lw=.8)
    a.plot([0,9],[i,i],color='#cbd5e1',lw=.8)
for x in (1,5):
    for y in (1,5):
        a.add_patch(Rectangle((x,y),1,1,facecolor='#cce8e5',edgecolor='#087e8b',lw=1.5))
        a.plot([x+1,x+1],[y,y+1],color='#c2410c',lw=4)
        a.plot(x,y,'o',color='#087e8b',ms=5)
a.plot(0,0,'o',color='#0f172a',ms=7);a.text(0,-.45,'root r',ha='left',fontsize=10)
a.plot([0,5,5],[0,0,5],color='#334155',lw=2,ls='--')
a.plot([5,6],[5,5],color='#334155',lw=2,ls='--')
a.text(4.6,3.5,'exterior path',rotation=90,ha='right',fontsize=10,color='#334155')
a.text(0,9.65,'Packed plaquettes on one slice of a 3D block',fontsize=10,fontweight='bold')
a.text(0,8.65,'Orange: private link, refreshed conditionally\nTeal: actual marked plaquette',fontsize=9,bbox=dict(facecolor='white',alpha=.9,edgecolor='none'))
a.text(0,-.85,'Paths avoid private links (detours use the third axis).',fontsize=9)
a=axes[1];a.set(xlim=(0,10),ylim=(0,10));a.axis('off')
def box(x,y,w,h,label,fc,ec):
    a.add_patch(Rectangle((x,y),w,h,facecolor=fc,edgecolor=ec,lw=1.6));a.text(x+w/2,y+h/2,label,ha='center',va='center',fontsize=10)
def arrow(x0,y0,x1,y1):
    a.add_patch(FancyArrowPatch((x0,y0),(x1,y1),arrowstyle='-|>',mutation_scale=14,color='#475569'))
box(1.2,7.8,7.6,1.4,'Two adjoint legs: Ad ⊗ Ad','#f1f5f9','#64748b')
arrow(5,7.8,2.4,6.5);arrow(5,7.8,7.6,6.5)
box(.25,4.5,4.3,2,'Nontrivial color sector\nHolonomy changes vectors','#e0f2ef','#087e8b')
box(5.45,4.5,4.3,2,'Invariant singlet\nHolonomy fixes tensor','#fef3c7','#b45309')
arrow(2.4,4.5,2.4,3.3);arrow(7.6,4.5,7.6,3.3)
box(.25,1.3,4.3,2,'Covariant Laplacian\nquenched floor ≥ c/(β L²)','#e0f2ef','#087e8b')
box(5.45,1.3,4.3,2,'Ordinary scalar gradient\nno holonomy floor','#fef3c7','#b45309')
a.text(5,.55,'Neither auxiliary operator is the physical OS Hamiltonian.',ha='center',fontsize=9)
fig.savefig(sys.argv[1] if len(sys.argv)>1 else 'ym_holonomy_coercivity.png',dpi=180)
