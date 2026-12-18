# Visual proof of the actual seed370 full-indexed event 210.
import json,sys
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
P=Path(__file__).resolve().parent;out=Path(sys.argv[1]) if len(sys.argv)>1 else P
q=json.loads((P/'visual-meet.json').read_text());v=q['meet'];C=q['triples'];assert v['leftDomain']==[148,479] and v['rightDomain']==[293,479]
assert set(C['148'])&set(C['293'])=={39}
fig,ax=plt.subplots(figsize=(12,6.1));ax.set(xlim=(0,12),ylim=(0,6));ax.axis('off');fig.patch.set_facecolor('white')
ax.text(.3,5.7,'Two unpaid rows require one common payment',fontsize=21,weight='bold',color='#172b4d')
ax.text(.3,5.25,'Actual original incidence — seed 370, full-source trace, event 210',fontsize=12,color='#475569')
def box(x,y,w,h,text,fc,ec):
 ax.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=.09',facecolor=fc,edgecolor=ec,lw=1.5));ax.text(x+w/2,y+h/2,text,ha='center',va='center',fontsize=13,color='#172b4d')
box(.5,3.97,5, .65,'Row 121 must be paid','#eef2f7','#64748b');box(6.5,3.97,5,.65,'Row 41 must be paid','#eef2f7','#64748b')
box(.5,2.65,3.2,.8,'Column 148\n39, 121, 149','#fff7ed','#b45309');box(4.4,2.65,3.2,.8,'Column 479\n41, 121, 160','#ecfdf5','#15803d');box(8.3,2.65,3.2,.8,'Column 293\n39, 41, 106','#fff7ed','#b45309')
for a,b in [(3,2.1),(3,6),(9,6),(9,9.9)]:ax.annotate('',xy=(b,3.49),xytext=(a,3.95),arrowprops=dict(arrowstyle='->',color='#64748b',lw=1.5))
ax.plot([2.1,2.1,9.9,9.9],[2.62,2.25,2.25,2.62],color='#b91c1c',lw=2);ax.text(6,2.08,'148 and 293 both pay row 39 — cannot choose both',ha='center',va='top',fontsize=12,color='#b91c1c',weight='bold')
ax.text(.5,1.24,'If 479 is absent, the only remaining alternatives conflict.',fontsize=13,color='#172b4d');ax.text(.5,.8,'Therefore 479 is forced in this residual bank.',fontsize=16,weight='bold',color='#15803d');ax.text(.5,.32,'The global clause also retains outside payments; this does not force 479 in every full-source cover.',fontsize=11,color='#475569')
fig.savefig(out/'demand-meet-proof.png',dpi=150,bbox_inches='tight',pad_inches=.15);plt.close(fig)
