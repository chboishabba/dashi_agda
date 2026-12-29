"""Actual original matched block lost only under the joint admission."""
import json
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
P=Path(__file__).resolve().parent;C=json.loads((P/'columns.json').read_text());z=json.loads((P/'recombined.json').read_text());X=json.loads((P/'incumbent.json').read_text())
a=z[39];e=a['run']['trace'][0];u,v,j,k=2,217,0,72;V=set(X)|set(a['L'])|set(a['R']);S=list(map(set,C))
assert e['kind']=='bound' and [u,v] in e['matching'] and j not in V and k not in V
assert S[u]&S[v]=={68} and S[u]&S[j]=={142} and S[v]&S[k]=={160} and not(S[j]&S[k] or S[u]&S[k] or S[v]&S[j])
fig,ax=plt.subplots(figsize=(11,5.6),facecolor='white');ax.set_xlim(0,11);ax.set_ylim(0,5.6);ax.axis('off');fig.subplots_adjust(left=.035,right=.965,top=.96,bottom=.06)
ax.text(.2,5.24,'A shared capacity loss is not a sum of marginal losses',fontsize=19,weight='bold',color='#172b4d')
ax.text(.2,4.85,'Actual seed 370 • bank 39 • one retained matching block',fontsize=11,color='#475569')
def box(x,y,w,h,j,col):
    ax.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=.04',edgecolor=col,facecolor='#f5f8fc',linewidth=1.5));ax.text(x+w/2,y+h/2,f'Column {j}\nRows {C[j]}',ha='center',va='center',fontsize=12,color='#172b4d')
box(.4,3.3,3.0,.8,u,'#2563eb');box(7.6,3.3,3,.8,v,'#2563eb');ax.plot([3.4,7.6],[3.7,3.7],color='#2563eb',lw=2);ax.text(5.5,3.94,'Conflict on row 68',ha='center',fontsize=11,color='#2563eb');ax.text(5.5,3.45,'Capacity: one column',ha='center',fontsize=11)
box(.4,1.8,3,.8,j,'#b45309');box(7.6,1.8,3,.8,k,'#b45309');ax.plot([1.9,1.9],[2.6,3.3],color='#b45309',lw=2);ax.plot([9.1,9.1],[2.6,3.3],color='#b45309',lw=2);ax.text(2.1,2.95,'row 142',fontsize=10,color='#b45309');ax.text(9.3,2.95,'row 160',fontsize=10,color='#b45309');ax.text(5.5,2.23,'Outside columns are disjoint',fontsize=11,ha='center',color='#397e70')
ax.text(.4,1.3,'Admit only 0: loss 0',fontsize=12,color='#475569');ax.text(7.6,1.3,'Admit only 72: loss 0',fontsize=12,color='#475569');ax.text(5.5,.74,'Admit both: loss 1',fontsize=18,weight='bold',ha='center',color='#b45309');ax.text(5.5,.24,'The block retains a payment until both endpoints are blocked. Count this correction once.',ha='center',fontsize=11,color='#475569');fig.savefig(P/'collective-admission.png',dpi=150,bbox_inches='tight');plt.close(fig)
