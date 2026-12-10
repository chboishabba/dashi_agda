import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np
import argparse,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--results',type=Path,required=True);p.add_argument('--output',type=Path,required=True);args=p.parse_args();args.output.mkdir(parents=True,exist_ok=True);data=json.loads(args.results.read_text())
plt.rcParams.update({'font.size':11,'svg.fonttype':'none','font.family':'DejaVu Sans'})
fig=plt.figure(figsize=(12,7.7),facecolor='white');fig.subplots_adjust(left=.08,right=.94,top=.83,bottom=.12,wspace=.28,hspace=.65)
fig.text(.08,.94,'W106  |  Separate physical constraints from reduced evolution',fontsize=19,weight='bold',color='#19354b')
fig.text(.08,.90,'Original wall geometry → source-only constraint test → finite comparison with the correct outer boundary',fontsize=12,color='#46566a')
ax=fig.add_subplot(2,2,(1,2));ax.set(xlim=(0,12),ylim=(0,3.2));ax.axis('off')
def box(x,y,w,h,title,sub):
 ax.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=.09',facecolor='#edf3f7',edgecolor='#65849c'));ax.text(x+w/2,y+h*.68,title,ha='center',weight='bold',fontsize=11);ax.text(x+w/2,y+h*.30,sub,ha='center',fontsize=10)
box(.1,1.3,3.3,1.2,'Material wall','Israel + Ward → linear Codazzi')
box(4.35,1.3,3.3,1.2,'Curved bulk','Wave of c = 2 div TR(Q reduced)')
box(8.6,1.3,3.3,1.2,'Outer face','10 free outgoing + 5 harmonic rows')
for a,b in [(3.45,4.28),(7.7,8.53)]:ax.annotate('',xy=(b,1.9),xytext=(a,1.9),arrowprops={'arrowstyle':'->','color':'#536679','lw':1.6})
ax.text(6,.62,'Known quadratic gauge V: add back to c; keep declared-gradient and source-seam errors.',ha='center',fontsize=11,color='#19354b');ax.text(6,.17,'Zero total harmonic constraint alone is not enough if the original physical source is inconsistent.',ha='center',fontsize=10,color='#9a4826')
ax=fig.add_subplot(2,2,3);cells=np.array([8,16,32]);e0=np.array(data['zero_outer']['metric_errors']);e1=np.array(data['nonzero_outer']['metric_errors']);ax.loglog(cells,e0,'o-',label='Zero exact outer trace');ax.loglog(cells,e1,'s-',label='Nonzero exact outer trace');ax.loglog(cells,e0[0]*(8/cells)**2,'--',label='Second-order reference',color='#7a8790');ax.set_xticks(cells,labels=['8','16','32']);ax.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter());ax.set_xlabel('Normal cells');ax.set_ylabel('Max metric error');ax.set_title('Manufactured tensor convergence',loc='left',weight='bold');ax.legend(fontsize=9);ax.grid(alpha=.2)
ax=fig.add_subplot(2,2,4);v=np.array(data['nonzero_outer']['outer_metric']);ax.plot(cells,v*1e6,'o-',color='#2c7c6c',label='W97 comparison');ax.axhline(125,color='#5c6b79',linestyle='--',label='Exact outer metric');ax.axhline(0,color='#a64d38',linestyle=':',label='Old Dirichlet condition');ax.set_xticks(cells);ax.set_ylim(-10,145);ax.set_xlabel('Normal cells');ax.set_ylabel('Outer metric × 10⁶');ax.set_title('Test that distinguishes the closures',loc='left',weight='bold');ax.legend(fontsize=9,loc='center right');ax.grid(alpha=.2)
fig.text(.08,.035,'Both tests use manufactured TT sources and extracted original coefficient/wall functions. They are not actual source admission or all-sector stability.',fontsize=10,color='#46566a')
for fmt in ('svg','png'):fig.savefig(args.output/('f8_w106_source_and_boundary.'+fmt),dpi=160)
