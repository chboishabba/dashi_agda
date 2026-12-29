# Draw actual strict row-projection control from the recorded original incidence.
import sys
from pathlib import Path
from check_pnp_bidi_star_controls_20261215 import NEG
from check_pnp_bidi_star_projection_20261215 import contract
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
P=Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd();P.mkdir(parents=True,exist_ok=True)
C=NEG;n=12
_,events,_=contract(C,n,(1<<n)-1,(1<<len(C))-1,'star',n);e=events[0];j=e['j'];N=set(e['normal']);support=set(e['support']);assert j==0 and N=={1,3,5} and support=={1,10}
fig=plt.figure(figsize=(15,7.4),facecolor='white');ax=fig.add_axes([.055,.14,.50,.67]);ax.set_xlim(-.7,len(C)+.1);ax.set_ylim(n+.5,-1.35);ax.set_aspect('equal');ax.axis('off')
for r in range(n):
 if r in N:ax.add_patch(Rectangle((-.45,r+.02),len(C)+.35,.96,facecolor='#e6effb',edgecolor='none'))
 ax.text(-.55,r+.5,str(r),ha='right',va='center',fontsize=10,color='#164e83' if r in N else '#475569')
for k,c in enumerate(C):
 ax.text(k+.5,-.2,str(k),ha='center',va='center',fontsize=10,fontweight='bold' if k in {j}|support else 'normal',color='#b45309' if k==j else '#b91c1c' if k in support else '#475569')
 for r in range(n):
  ax.add_patch(Rectangle((k+.06,r+.06),.88,.88,facecolor='white',alpha=.23,edgecolor='#cbd5e1',lw=.5))
  if r in c:ax.add_patch(Rectangle((k+.16,r+.16),.68,.68,facecolor='#d97706' if k==j else '#dc2626' if k in support else '#64748b',edgecolor='none'))
 ax.text(k+.5,n+.22,'1' if k in support else '0',ha='center',va='center',fontsize=11,fontweight='bold' if k in support else 'normal',color='#b91c1c' if k in support else '#64748b')
ax.text(-.55,n+.22,'XOR',ha='right',va='center',fontsize=10,fontweight='bold');fig.text(.055,.84,'1  Read the original incidence',fontsize=17,fontweight='bold',color='#172b4d');fig.text(.055,.798,'Rows are requirements; each column pays three rows.',fontsize=12,color='#475569')
b=fig.add_axes([.595,.16,.37,.67]);b.axis('off')
b.text(0,1,'2  Test column 0 as a whole',fontsize=17,fontweight='bold',color='#172b4d',va='top');b.text(0,.87,'Column 0 pays rows 1, 4 and 5.\nColumns 1 and 10 both overlap it.\nIf 0 is selected, 1 and 10 must be absent.',fontsize=13,linespacing=1.5,va='top',color='#334155')
b.text(0,.57,'3  Combine rows 1, 3 and 5',fontsize=17,fontweight='bold',color='#172b4d');b.text(0,.49,'Every original row must be paid once.\nXOR the three highlighted rows:',fontsize=13,linespacing=1.5,va='top',color='#334155');b.text(.04,.30,r'$x_1\ \oplus\ x_{10}=1$',fontsize=24,color='#164e83');b.text(.04,.16,r'$0\ \oplus\ 0=0\ \neq\ 1$',fontsize=24,color='#b91c1c');b.text(0,.025,'Therefore column 0 cannot occur in any full cover.',fontsize=12,fontweight='bold',color='#172b4d')
fig.text(.055,.935,'Why locally supported choices can fail jointly',fontsize=24,fontweight='bold',color='#0f172a');fig.text(.055,.045,'Actual 12-row / 16-column control. Blue rows form the parity certificate; orange = proposed column; red = required but conflicting payments.',fontsize=11,color='#475569');fig.savefig(P/'star-proof.png',dpi=150,bbox_inches='tight',pad_inches=.25);fig.savefig(P/'star-proof.svg',bbox_inches='tight',pad_inches=.25)
