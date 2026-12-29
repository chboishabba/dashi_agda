"""Visualize exact measured cut profiles, not an illustrative width estimate."""
import json
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
P=Path(__file__).resolve().parent;z=json.loads((P/'rank-profile.json').read_text())
fig,axs=plt.subplots(2,2,figsize=(12,8));fig.suptitle('Shared original row interface: geometry and affine rank',fontsize=18,fontweight='bold');fig.subplots_adjust(top=.87,hspace=.5,wspace=.32,bottom=.09)
for ax,tag,label in [(axs[0,0],'full','Full original source (192 unpaid rows)'),(axs[0,1],'conditioned','Conditioned source (165 unpaid rows)')]:
    for policy,style in [('natural','--'),('greedy','-'),('rank',':')]:
        q=z[tag+'-'+policy];ax.plot(range(q['rows']+1),q['dimension'],style,label=f'{policy}: rank')
    q=z[tag+'-greedy'];ax.plot(q['width'],color='#8f99a4',alpha=.65,label='greedy: physical width');ax.set_title(label,fontsize=12);ax.set_ylabel('Interface dimension / rows');ax.set_xlabel('Original rows retired');ax.legend(fontsize=8);ax.grid(alpha=.18)
for ax,key,label in [(axs[1,0],'cycles','Cyclic triple partitions'),(axs[1,1],'cubicBipartite','Connected cubic bipartite incidence')]:
    a=z[key];x=[q.get('n',q.get('rows')) for q in a];ax.plot(x,[q['width'] for q in a],'o-',label='physical width');ax.plot(x,[q['dim'] for q in a],'s-',label='affine dimension');ax.plot(x,[q['T']['peak'] for q in a],'^--',label='realized states');ax.set_title(label,fontsize=12);ax.set_xlabel('Original rows');ax.set_ylabel('Width / dimension / states');ax.set_ylim(bottom=0);ax.legend(fontsize=8);ax.grid(alpha=.18)
fig.text(.5,.015,'The two structured controls have bounded affine state despite growing source size. Seed 370 does not show that reduction.',ha='center',fontsize=10);fig.savefig(P/'row-interface-profile.png',dpi=160);plt.close(fig)
