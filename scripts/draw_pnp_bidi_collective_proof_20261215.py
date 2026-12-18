"""Render the first recorded full-source absorption proof."""
import json
from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
p=Path(__file__).parent
C=json.loads((p/'columns.json').read_text())
z=json.loads((p/'full-collapse-root.json').read_text())['records'][0]['run']
e=next(e['steps'][0] for e in z['events'] if e['kind']=='absorb-batch')
a,b,path=e['reductions'][0]
assert e['keep']==[292,769] and a==149 and b==769 and path==[[149,74,-1],[74,769,115]]
assert set(C[74])&set(C[37])=={99} and 115 in C[37] and 115 in C[384]
fig,ax=plt.subplots(figsize=(11.2,5.2));fig.patch.set_facecolor('#ffffff');ax.set_xlim(0,11.2);ax.set_ylim(0,5.2);ax.axis('off')
def box(x,y,w,h,txt,c='#315c8a',fc='#f0f5fb',fs=15):
    ax.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=0.04,rounding_size=.12',edgecolor=c,facecolor=fc,linewidth=1.4));ax.text(x+w/2,y+h/2,txt,ha='center',va='center',fontsize=fs,color='#162b40')
def arrow(x,y,x2,y2,txt):
    ax.annotate('',xy=(x2,y2),xytext=(x,y),arrowprops=dict(arrowstyle='-|>',lw=1.5,color='#526579'));ax.text((x+x2)/2,(y+y2)/2+.25,txt,fontsize=10,ha='center',color='#526579')
ax.text(.35,4.85,'Actual absorption certificate • seed 370',fontsize=19,weight='bold',color='#162b40')
ax.text(.35,4.5,'First recorded full-source absorption, clause 1373 (zero-based IDs)',fontsize=10.5,color='#526579')
box(.45,3.12,2.4,.78,r'$x_{74}$'+'\n'+str(C[74]),fs=13);box(4.4,3.12,2.4,.78,r'$\neg x_{37}$'+'\n'+str(C[37]),fs=13);box(8.35,3.12,2.4,.78,r'$x_{384}$'+'\n'+str(C[384]),fs=13)
arrow(2.9,3.51,4.35,3.51,'overlap row 99');arrow(6.85,3.51,8.3,3.51,'live row 115')
ax.text(.45,2.65,'Residual clause before contraction',fontsize=12,weight='bold',color='#162b40')
box(.45,1.78,10.3,.65,r'$x_{74}\ \vee\ \neg x_{146}\ \vee\ x_{384}$',fs=18)
ax.annotate('',xy=(5.6,1.05),xytext=(5.6,1.75),arrowprops=dict(arrowstyle='-|>',lw=1.5,color='#526579'))
box(.45,.35,10.3,.65,r'$\neg x_{146}\ \vee\ x_{384}$'+'   +   18 original outside escape literals',c='#2a715a',fc='#eff8f4',fs=15)
ax.text(10.75,.10,'Binary only within the recorded residual; globally guarded.',ha='right',fontsize=10,color='#526579')
fig.savefig(p/'collective-actual-proof.png',dpi=150,bbox_inches='tight');plt.close(fig)
