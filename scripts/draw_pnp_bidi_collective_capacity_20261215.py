# Exact data-derived plot: projection onto the two decisive demand payments.
import json
from pathlib import Path
from fractions import Fraction
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
P=Path(__file__).resolve().parent
s=json.loads((P/'collective-strict.json').read_text());f=json.loads((P/'collective-frontier.json').read_text());z=next(x for x in f['full'] if x['node']==s['node'] and x['choice']==s['choice'])['all'];w=dict(z['alpha']);a,b=[w[i] for i in s['learnedIndices']];c=sum(w for _,w in z['beta'])-sum(w[i] for i in w if i not in s['learnedIndices']);assert (a,b,c)==(38626,31582,69554)
D=list(map(set,s['liveDomains']));points={k:[sum(Fraction(p,q) for j,p,q in v['weights'] if j in d) for d in D] for k,v in s['results'].items() if 'weights' in v}
assert all(a*x+b*y<=c for x,y in points.values()) and a+b>c
fig,ax=plt.subplots(figsize=(10.5,6.3));fig.subplots_adjust(left=.12,right=.96,bottom=.20,top=.78)
x=np.linspace(.72,1.22,400);line=(c-a*x)/b
ax.fill_between(x,.68,np.clip(line,.68,1.23),color='#e6eef7',alpha=.95,label='Allowed by verified capacity inequality')
ax.fill_between([1,1.22],1,1.23,color='#fbdedb',label='Both learned requirements paid')
ax.plot(x,line,color='#164e83',lw=2.4,label='Certified separating line');ax.axvline(1,color='#64748b',ls='--',lw=1);ax.axhline(1,color='#64748b',ls='--',lw=1)
for k,(p,q) in points.items():
    label={'rows':'Rows alone','first':'First demand alone','second':'Second demand alone'}[k]
    ax.scatter([float(p)],[float(q)],s=65,zorder=5,color={'rows':'#4b5563','first':'#0d766e','second':'#0d766e'}[k]);ax.annotate(label,(float(p),float(q)),xytext=({'rows':(10,-13),'first':(10,8),'second':(-15,12)}[k]),textcoords='offset points',ha='right' if k=='second' else 'left',fontsize=10)
ax.scatter([1],[1],marker='x',s=110,color='#b91c1c',linewidth=2.8,zorder=6);ax.annotate('Joint target (1, 1)\nexceeds capacity by 654',(1,1),xytext=(1.035,1.095),arrowprops={'arrowstyle':'->','color':'#b91c1c'},color='#991b1b',fontsize=11)
ax.set(xlim=(.72,1.22),ylim=(.68,1.23),xlabel='Payment of requirement guarded by column 486',ylabel='Payment of requirement guarded by column 249');ax.grid(alpha=.17);ax.set_axisbelow(True)
fig.text(.12,.94,'Why two learned requirements cannot be paid together',fontsize=20,fontweight='bold',color='#172b4d');fig.text(.12,.845,'Actual seed-370 branch: node 9996, column 302; 114 unpaid rows, 181 live columns.',fontsize=11,color='#475569');fig.text(.12,.105,r'Exact certificate: $38626\,s_1+31582\,s_2\leq69554$.  The target $s_1,s_2\geq1$ requires at least $70208$.',fontsize=11,color='#172b4d');fig.text(.12,.05,'Blue shading is a necessary half-plane, not a claim that every shaded point is feasible. Dots are exact rational witnesses.',fontsize=9.5,color='#475569');fig.savefig(P/'collective-capacity-proof.png',dpi=160);fig.savefig(P/'collective-capacity-proof.svg')
