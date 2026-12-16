import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
import numpy as np, json
from math import sqrt
from pathlib import Path
import argparse
ap=argparse.ArgumentParser();ap.add_argument('--results',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);args=ap.parse_args()
root=args.out;root.mkdir(parents=True,exist_ok=True);results=json.loads(args.results.read_text())
fig, ax=plt.subplots(2,2,figsize=(12.5,10.5),layout='constrained'); fig.patch.set_facecolor('#fff')
fig.suptitle('Keep the actual geometry: sites, configurations and procedural gates', fontsize=20,weight='bold')
colors=['#1767a0','#148579','#8d489c']; labels=['Sign (S)','Object (O)','Interpretant (I)']
def grid(a):
    a.set_xlim(-1.45,1.45);a.set_ylim(1.45,-1.45);a.set_aspect('equal');a.set_xticks([-1,0,1]);a.set_yticks([-1,0,1]);a.grid(alpha=.25);a.set_xlabel('Column');a.set_ylabel('Row')
a=ax[0,0]; grid(a); a.set_title('1. Original phase t₀: zero planar area',loc='left',weight='bold')
a.plot([-1,1],[-1,1],color='#999',lw=2,zorder=1)
for (r,c),col,label,offset in zip(results['phase'][0]['sites'],colors,labels,[(8,-15),(-12,12),(12,-8)]):
    a.scatter(c,r,s=120,color=col,zorder=3);a.annotate(label,(c,r),xytext=offset,textcoords='offset points',ha='right' if c==1 else 'left',color=col,fontsize=11,weight='bold')
a.text(.5,-.22,'Three sites, one line. No extra vertex or filled face.',transform=a.transAxes,ha='center',fontsize=11)
a=ax[0,1];a.set_title('2. Genuine triangle in configuration space',loc='left',weight='bold'); a.set_aspect('equal');a.axis('off');a.set_xlim(-.85,4.3);a.set_ylim(-.9,3.9)
D=12; l=sqrt(D); v=np.array([[0,0],[l,0],[l/2,sqrt(3)*l/2]])
for i in range(3):
    j=(i+1)%3;a.add_patch(FancyArrowPatch(v[i],v[j],arrowstyle='-|>',mutation_scale=18,shrinkA=12,shrinkB=12,color='#1767a0',lw=2.5));
    mid=(v[i]+v[j])/2; a.text(mid[0],mid[1]+(-.18 if i==0 else .1),'√12',fontsize=10,ha='center',bbox=dict(facecolor='white',edgecolor='none',pad=1))
for i,(x,y) in enumerate(v):a.scatter(x,y,s=150,color=colors[i],zorder=3)
for (x,y),s,offset in zip(v,['t₀: (S,O,I)','t₄: (O,I,S)','t₈: (I,S,O)'],[(0,-26),(0,-26),(0,15)]):a.annotate(s,(x,y),xytext=offset,textcoords='offset points',ha='center',fontsize=11,weight='bold')
a.text(.5,-.01,'Each vertex is an entire six-coordinate state.\nForward +4; converse −4. No point V.',transform=a.transAxes,ha='center',fontsize=11)
a=ax[1,0];grid(a);a.set_title('3. Actual donor motion of Sign, t₀ → t₄',loc='left',weight='bold')
route=[(-1,-1),(-1,0),(0,0),(1,0),(1,1)]
for i,((r,c),(s,d)) in enumerate(zip(route,route[1:])):a.add_patch(FancyArrowPatch((c,r),(d,s),arrowstyle='-|>',mutation_scale=17,shrinkA=8,shrinkB=8,color=colors[0],lw=2.8))
for i,(r,c) in enumerate(route):a.scatter(c,r,s=95,color=colors[0],zorder=3);a.annotate('t'+str(i),(c,r),xytext=(10,-10),textcoords='offset points',fontsize=10,weight='bold')
a.text(.5,-.22,'Four unit edges from the existing orbit, not an inserted\nprocedural point. The other strands follow phase-shifted paths.',transform=a.transAxes,ha='center',fontsize=11)
a=ax[1,1];a.set_title('4. Five antipodal classes: not a pentagon',loc='left',weight='bold');a.axis('off');a.set_xlim(-.7,3.7);a.set_ylim(-1.15,3.4)
pos={'A':(0,2),'B':(0,0.6),'C':(3,2.7),'D+':(3,1.3),'D-':(3,-.1)}
for x,y in results['edges']:
    a.plot([pos[x][0],pos[y][0]],[pos[x][1],pos[y][1]],color='#777',alpha=.65,lw=1.8,zorder=1)
for k,(x,y) in pos.items():
    a.scatter(x,y,s=500,color='#1767a0' if k in ('A','B') else '#148579',zorder=3);a.text(x,y,k,ha='center',va='center',color='white',weight='bold',fontsize=12)
for k,t in {'A':'row axis','B':'column axis','C':'centre','D+':'same-sign diagonal','D-':'opposite-sign diagonal'}.items():
    x,y=pos[k];a.text(x,y-.29,t,ha='center',va='top',fontsize=10)
a.text(.5,-.07,'Every unit step crosses between the two colour groups.\nAn odd five-step closed walk is impossible.',transform=a.transAxes,ha='center',fontsize=11)
for a in ax.flat:
    for s in a.spines.values(): s.set_color('#aaa')
fig.savefig(root/'qef_geometry_corrected.png',dpi=170,bbox_inches='tight');fig.savefig(root/'qef_geometry_corrected.svg',bbox_inches='tight');plt.close(fig)
