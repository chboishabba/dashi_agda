"""Render an actual original boundary obstruction and the exact coverage count."""
import json
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
P=Path(__file__).resolve().parent;e=json.loads((P/'receipt.json').read_text())['actualExample'];chosen=set(e['block'])
fig=plt.figure(figsize=(13,8),facecolor='white');fig.suptitle('One original refusal, many boundary assignments',fontsize=21,fontweight='bold',y=.97)
ax=fig.add_axes([.07,.24,.86,.62]);ax.set_xlim(0,10);ax.set_ylim(-.7,len(e['postings'])+.5);ax.axis('off')
ax.text(.15,len(e['postings'])+.1,f"Original row {e['row']} must be paid by the left region",fontsize=15,weight='bold',color='#19344b')
ax.text(.2,len(e['postings'])-.55,'Original payer',fontsize=11,weight='bold');ax.text(3.1,len(e['postings'])-.55,'Boundary blockers (right region pays the row)',fontsize=11,weight='bold')
for i,(j,rr) in enumerate(e['postings']):
 y=len(e['postings'])-1.6-i;ax.text(.35,y+.25,f'Column {j}',va='center',fontsize=12)
 ax.plot([2.0,2.8],[y+.25,y+.25],color='#6b8298')
 for k,r in enumerate(rr):
  x=3.15+2*k;c='#b45309' if r in chosen else '#397e70';ax.add_patch(FancyBboxPatch((x,y),1.55,.5,boxstyle='round,pad=.03',facecolor='#fff6e5' if r in chosen else '#e9f6f2',edgecolor=c));ax.text(x+.775,y+.25,f'Row {r}',ha='center',va='center',fontsize=11,color=c)
 if len(rr)>1:ax.text(4.93,y+.25,'OR',ha='center',va='center',fontsize=10,color='#4b5563')
ax.text(7.0,4.8,'Every payer\nmust be blocked',fontsize=13,weight='bold',color='#19344b');ax.text(7.0,3.8,'AND across payers\nOR within each payer',fontsize=12,color='#475569');ax.text(7.0,1.7,'Orange: retained\nsigned-cut blocker\nGreen: alternate blocker',fontsize=11,color='#475569')
ax2=fig.add_axes([.12,.11,.76,.095]);values=[e['cylinder'],e['factored']];ax2.barh([1,0],values,color=['#b45309','#397e70'],height=.55);ax2.set_yticks([1,0],['Signed cut','Factored proof']);ax2.set_xlim(0,4400);ax2.set_xticks([]);ax2.spines[:].set_visible(False)
for i,v in enumerate(values):ax2.text(v+80,1-i,f'{v:,}',va='center',fontsize=12,weight='bold')
fig.text(.12,.045,f"Of {e['total']:,} assignments to the {len(e['support'])} relevant boundary bits. These are Boolean assignments, not counts of realizable right-region packings.",fontsize=10,color='#475569')
fig.savefig(P/'lazy-interface-proof.png',dpi=150,bbox_inches='tight');plt.close(fig)
