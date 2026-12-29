"""Generate the W104 visual proof from the same filter and source model."""
import argparse
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
from check_engineered_gravity_w104_conformal import filters, diagnostics


def draw(output):
    output.mkdir(parents=True,exist_ok=True)
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':12,'axes.spines.top':False,'axes.spines.right':False,'svg.fonttype':'none'})
    blue='#2456a6';orange='#a65413';green='#176c51';ink='#182735';gray='#617080';paper='#f7f8fa'
    fig=plt.figure(figsize=(13.6,16.4),facecolor=paper)
    gs=fig.add_gridspec(6,2,height_ratios=[.63,1.18,1.48,1.43,1.45,.78],left=.075,right=.96,bottom=.045,top=.965,hspace=.61,wspace=.28)
    def note(ax,x,y,text,**kw):ax.text(x,y,text,transform=ax.transAxes,**kw)
    def title(ax,s):ax.set_title(s,loc='left',weight='bold',fontsize=15,pad=12,color=ink)
    ax=fig.add_subplot(gs[0,:]);ax.axis('off')
    note(ax,0,.96,'W104  |  From moving resonances to a fixed energy estimate',fontsize=21,weight='bold',color=ink,va='top')
    note(ax,0,.41,'The original F8 wall couples two material waves to a five-dimensional metric field.',fontsize=13,color=ink,va='top')
    note(ax,0,.08,'A conformal-time change keeps both wave speeds fixed. We retain both signed stress channels.',fontsize=12,color=gray,va='top')
    ax=fig.add_subplot(gs[1,:]);ax.axis('off');title(ax,'1   The actual boundary problem (conformal chart)')
    ax.add_patch(FancyBboxPatch((.24,.19),.52,.58,boxstyle='round,pad=.018',transform=ax.transAxes,facecolor='#e9eef8',edgecolor=blue,lw=1.6))
    note(ax,.5,.62,'Metric field inside the collar',ha='center',weight='bold',color=blue,fontsize=14)
    note(ax,.5,.45,'Bulk wave energy + normal gradients',ha='center',color=ink)
    note(ax,.5,.30,'No division by a normal-mode trace',ha='center',color=gray)
    note(ax,.015,.76,'Material wall',weight='bold',color=ink,fontsize=13)
    note(ax,.015,.61,'Clock: speed 1',color=blue,fontsize=12)
    note(ax,.015,.47,'Fluid: speed 1/√3',color=orange,fontsize=12)
    note(ax,.015,.27,'Stress ↔ metric',color=ink,fontsize=11)
    for y in (.41,.54):ax.add_patch(FancyArrowPatch((.18,y),(.24,y),arrowstyle='<->',mutation_scale=14,color=ink,transform=ax.transAxes))
    note(ax,.80,.76,'Outer face',weight='bold',color=ink,fontsize=13)
    note(ax,.80,.59,'Outgoing energy',color=green,fontsize=11)
    note(ax,.80,.45,'Harmonic rows',color=green,fontsize=11)
    ax.add_patch(FancyArrowPatch((.76,.54),(.80,.54),arrowstyle='->',mutation_scale=16,color=green,transform=ax.transAxes))
    note(ax,.24,.05,'n = 0',color=gray);note(ax,.76,.05,'n = 1/8',color=gray,ha='right')
    t=np.linspace(1,1.05,200)
    ax=fig.add_subplot(gs[2,0]);title(ax,'2a   Original coordinate time')
    for s,c,l in [(1,blue,'Clock'),(1/3,orange,'Acoustic')]:
        ax.fill_between(t,np.sqrt(s-1/12)/t,np.sqrt(s+1/12)/t,color=c,alpha=.13)
        ax.plot(t,np.sqrt(s)/t,color=c,lw=2.4,label=l)
    ax.set(xlabel='Background time t',ylabel='Local frequency / spatial k',ylim=(.42,1.10));ax.legend(loc='center left',frameon=False);ax.grid(alpha=.16)
    ax=fig.add_subplot(gs[2,1]);title(ax,'2b   Conformal time: τ = log t')
    for s,c,l in [(1,blue,'Clock'),(1/3,orange,'Acoustic')]:
        ax.axhspan(np.sqrt(s-1/12),np.sqrt(s+1/12),color=c,alpha=.13)
        ax.axhline(np.sqrt(s),color=c,lw=2.4,label=l)
    ax.set(xlim=(0,np.log(1.05)),xlabel='Conformal time τ',ylabel='Conformal frequency / k',ylim=(.42,1.10));ax.grid(alpha=.16)
    note(ax,.02,.44,'The local frequency rescales by t.\nThis is a change of variable, not a global FFT identity.',fontsize=10,color=gray)
    x=np.linspace(0,1.23,1000)
    ax=fig.add_subplot(gs[3,0]);title(ax,'3a   The full signed pairing')
    ax.plot(x,8*x*x-6,color=blue,lw=2.3,label='Clock / K');ax.plot(x,4-6*x*x,color=orange,lw=2.3,label='Acoustic / w');ax.axhline(0,color=ink,lw=1)
    for s,c in [(1,blue),(1/3,orange)]:ax.axvspan(np.sqrt(s-1/12),np.sqrt(s+1/12),color=c,alpha=.12)
    ax.scatter([1,1/np.sqrt(3)],[2,2],color=[blue,orange],zorder=4)
    ax.annotate('+2 at each active speed',(1,2),(.62,5.0),arrowprops=dict(arrowstyle='->',color=blue),fontsize=10,color=ink)
    ax.set(xlabel='|conformal frequency| / k',ylabel='Normalized pairing',ylim=(-6.7,6.7));ax.legend(loc='center left',frameon=False,fontsize=10);ax.grid(alpha=.16)
    ax=fig.add_subplot(gs[3,1]);title(ax,'3b   Keep every frequency')
    f=filters(x);ax.stackplot(x,f[1]**2,f[0]**2,f[2]**2,colors=[orange,blue,'#c4cbd4'],alpha=.86,labels=['Acoustic','Clock','Complement'])
    ax.set(xlabel='|conformal frequency| / k',ylabel='Squared filter weight',ylim=(0,1.04),xlim=(0,1.23));ax.legend(loc='lower left',frameon=True,fontsize=10,ncol=1);ax.grid(alpha=.14)
    note(ax,.04,.93,'Sum = 1: nothing discarded',color=ink,fontsize=11,weight='bold')
    ax=fig.add_subplot(gs[4,0]);title(ax,'4a   Why the half-derivative matters')
    lam=np.geomspace(32,4096,200);d=1/8;den=lam*(1-np.exp(-2*lam*d));ax.loglog(lam,lam/den,color=green,lw=2.5,label='Correct trace / energy');ax.loglog(lam,lam*lam/den,color='#9b3e3e',lw=2.5,label='Too strong / energy')
    ax.set(xlabel='Frequency scale Λ',ylabel='Trace cost / bulk energy');ax.legend(loc='upper left',frameon=False,fontsize=10);ax.grid(alpha=.2,which='both')
    note(ax,.04,.22,'Exact boundary layer: P(n) = exp(−Λ n).\nThe bulk pays Λ|P(0)|², not Λ²|P(0)|².',fontsize=10,color=ink)
    ax=fig.add_subplot(gs[4,1]);title(ax,'4b   Test the filter commutator')
    rows=np.array(diagnostics());ks=rows[:,0];ax.loglog(ks,rows[:,1],'o-',color=blue,label='L² norm');ax.loglog(ks,rows[:,2],'s-',color=orange,label='Half-trace norm');ax.loglog(ks,rows[-1,1]*ks[-1]/ks,'--',color=blue,alpha=.6,label='1/k guide');ax.loglog(ks,rows[-1,2]*np.sqrt(ks[-1]/ks),'--',color=orange,alpha=.6,label='1/√k guide')
    ax.set(xlabel='Spatial frequency k',ylabel='Shift-fixture operator norm');ax.legend(loc='lower left',frameon=False,fontsize=9,ncol=2);ax.grid(alpha=.2,which='both')
    note(ax,.96,.94,'Periodic diagnostic, not a continuum proof.',ha='right',fontsize=10,color=gray)
    ax=fig.add_subplot(gs[5,:]);ax.axis('off');title(ax,'5   Close the estimate before checking the physical source')
    cells=[(.005,.31,'Bulk + wall energy','Signed active work; other\nfrequencies recovered'),(.35,.30,'Causal reduced construction','Weight continuation; smooth\ncompatible initial data'),(.695,.30,'Pending physical admission','Still check original Ward,\nBianchi, Gauss and Israel')]
    for xx,ww,a,b in cells:
        ax.add_patch(FancyBboxPatch((xx,.08),ww,.74,boxstyle='round,pad=.008',facecolor='#e8f1ed' if xx<.6 else '#f1ece5',edgecolor=green if xx<.6 else orange,transform=ax.transAxes))
        note(ax,xx+ww/2,.60,a,ha='center',va='center',weight='bold',color=ink,fontsize=12)
        note(ax,xx+ww/2,.29,b,ha='center',va='center',color=ink,fontsize=10)
    for x0,x1 in ((.315,.35),(.65,.695)):ax.add_patch(FancyArrowPatch((x0,.45),(x1,.45),arrowstyle='->',mutation_scale=14,color=ink,transform=ax.transAxes))
    fig.savefig(output/'f8_w104_visual_proof.png',dpi=160,facecolor=paper)
    fig.savefig(output/'f8_w104_visual_proof.svg',facecolor=paper)
    plt.close(fig)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);draw(p.parse_args().output)
