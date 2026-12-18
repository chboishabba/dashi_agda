#!/usr/bin/env python3
"""Explain the actual donor route and C3 x C3 character pencil."""
import argparse, json
from pathlib import Path
from math import sin, cos, pi
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

ap=argparse.ArgumentParser(); ap.add_argument('--results',type=Path,required=True); ap.add_argument('--out',type=Path,required=True); args=ap.parse_args()
data=json.loads(args.results.read_text()); seq=data['orbit']; args.out.mkdir(parents=True,exist_ok=True)
fig,axs=plt.subplots(2,2,figsize=(12.8,10.8),layout='constrained'); fig.patch.set_facecolor('white')
fig.suptitle('Three → nine → five: the original orbit supplies the pentagram',fontsize=19,weight='bold')
blue='#27698c'; teal='#167d73'; purple='#8857a4'; gold='#a76c23'; gray='#64748b'
colors={'C':gold,'A':blue,'B':blue,'D+':teal,'D-':purple}
def grid(ax,title):
    ax.set_title(title,loc='left',fontsize=13,weight='bold'); ax.set_aspect('equal'); ax.set_xlim(-1.48,1.48); ax.set_ylim(-1.48,1.48)
    ax.set_xticks([-1,0,1],['ζ²','1','ζ']); ax.set_yticks([-1,0,1],['ζ²','1','ζ']); ax.grid(alpha=.22); ax.set_xlabel('Second phase'); ax.set_ylabel('First phase')
def arrow(ax,p,q,c=teal,style='-',rad=0):
    ax.add_patch(FancyArrowPatch((p[1],p[0]),(q[1],q[0]),arrowstyle='-|>',mutation_scale=16,color=c,lw=2.6,linestyle=style,connectionstyle=f'arc3,rad={rad}',shrinkA=10,shrinkB=10,zorder=3))
a=axs[0,0]; grid(a,'1  Four opposed directions share one centre')
for p,q,c in [((-1,0),(1,0),blue),((0,-1),(0,1),blue),((-1,-1),(1,1),teal),((-1,1),(1,-1),purple)]:
    a.plot([p[1],q[1]],[p[0],q[0]],color=c,lw=2.8,alpha=.85); a.scatter([p[1],q[1]],[p[0],q[0]],s=95,color=c,zorder=4)
a.scatter(0,0,s=130,color=gold,zorder=5)
a.text(.5,-.23,'Nine coordinate pairs: 1 centre + 4 opposite pairs.\nFour zero-character directions: x, y, x+y, x−y.',ha='center',transform=a.transAxes,fontsize=11)
a=axs[0,1]; grid(a,'2  The real six-step half-orbit (t₂ → t₈)')
for t in range(2,8): arrow(a,seq[t],seq[t+1],gray if t>=6 else teal)
for t in range(2,8):
    r,c=seq[t]; a.scatter(c,r,s=100,color=gold if t==2 else (gray if t==7 else teal),zorder=4); a.annotate('t'+str(t)+(('/t8') if t==2 else ''),(c,r),xytext=(9,8),textcoords='offset points',fontsize=10,weight='bold')
a.text(.5,-.23,'The last two unit steps return to the centre.\nThey are already present in the donor, not inserted.',ha='center',transform=a.transAxes,fontsize=11)
a=axs[1,0]; grid(a,'3  Compose the last commuting square')
for t in range(2,6): arrow(a,seq[t],seq[t+1])
arrow(a,seq[6],seq[8],purple); arrow(a,seq[6],seq[7],gray,'--'); arrow(a,seq[7],seq[8],gray,'--')
for t in (2,3,4,5,6,7):
    r,c=seq[t]; a.scatter(c,r,s=100 if t!=7 else 45,color=gray if t==7 else colors[['C','A','D+','B','D-'][t-2]],zorder=4)
    a.annotate('t'+str(t)+(('/t8') if t==2 else ''),(c,r),xytext=(9,8),textcoords='offset points',fontsize=10)
a.text(.45,-.55,'ζ × ζ² = 1',color=purple,weight='bold',fontsize=12,ha='center',bbox=dict(fc='white',ec='none',alpha=.9))
a.text(.5,-.23,'Purple: two independent phase updates, one macro edge.\nDashed: original two-step expansion retained.',ha='center',transform=a.transAxes,fontsize=11)
a=axs[1,1]; a.set_title('4  The resulting five-class cycle, drawn as a star',loc='left',fontsize=13,weight='bold'); a.set_aspect('equal'); a.axis('off'); a.set_xlim(-1.55,1.55); a.set_ylim(-1.44,1.42)
order=['C','A','D+','B','D-']; pos={k:(cos(pi/2-4*pi*i/5),sin(pi/2-4*pi*i/5)) for i,k in enumerate(order)}
for i,k in enumerate(order):
    l=order[(i+1)%5]; a.add_patch(FancyArrowPatch(pos[k],pos[l],arrowstyle='-|>',mutation_scale=17,lw=2.8,color=purple if i==4 else teal,shrinkA=13,shrinkB=13))
for k,(x,y) in pos.items():
    a.scatter(x,y,s=390,color=colors[k],zorder=4); a.text(x,y,k,color='white',weight='bold',ha='center',va='center',fontsize=12)
for k,name in zip(order,['Centre class','First axis','Same-sign diag.','Second axis','Opposite diag.']):
    x,y=pos[k]; a.text(x*1.12,y*1.12+(0.16 if k in ('D+','B') else -0.08 if k in ('A','D-') else 0.12),name,ha='center',va='center',fontsize=9)
a.text(.5,-.12,'Same five-class graph as the pentagon. Crossings are not nodes.\nA selected path quotient, not an ordinary ζ rotation.',transform=a.transAxes,ha='center',fontsize=11)
fig.savefig(args.out/'qef_zeta_pentagram.png',dpi=160,bbox_inches='tight'); fig.savefig(args.out/'qef_zeta_pentagram.svg',bbox_inches='tight'); plt.close(fig)
