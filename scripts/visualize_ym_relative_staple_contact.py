"""Illustrate original opposite probes and the exact contact split."""
import sys
from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


def main(path):
    fig,(ax,bx)=plt.subplots(1,2,figsize=(12,4.8),layout='constrained')
    fig.suptitle('A local invariant contact is not the surviving physical interaction',fontsize=15,weight='bold')
    for y in range(5):
        ax.plot([0,1],[y,y],color='0.7',lw=2)
        if y%2==0:
            ax.plot([0,1],[y,y],color='#16869a',lw=5,solid_capstyle='round')
    for x in (0,1):
        ax.plot([x,x],[0,4],color='0.55',lw=2)
        ax.scatter([x]*5,range(5),s=18,color='0.3',zorder=3)
    for y in (1,3):
        ax.plot([0,1],[y,y],color='#bd7545',lw=3,ls='--')
        ax.text(1.16,y,'centre star',va='center',fontsize=10)
    ax.text(1.16,0,'probe',va='center',color='#16869a')
    ax.text(1.16,2,'shared probe',va='center',color='#16869a')
    ax.text(1.16,4,'probe',va='center',color='#16869a')
    ax.annotate('',xy=(-.18,2),xytext=(-.18,0),arrowprops={'arrowstyle':'<->','color':'#16869a'})
    ax.annotate('',xy=(-.18,4),xytext=(-.18,2),arrowprops={'arrowstyle':'<->','color':'#16869a'})
    ax.text(-.25,1,'pair A',ha='right',va='center'); ax.text(-.25,3,'pair B',ha='right',va='center')
    ax.set(xlim=(-.8,2.15),ylim=(-.5,4.5),title='1. Opposite probes in one independent colour'); ax.axis('off')
    bx.set(xlim=(0,1),ylim=(0,1),title='2. Exact split on the original conditional law'); bx.axis('off')
    def box(x,y,w,h,text,color):
        bx.add_patch(FancyBboxPatch((x,y),w,h,boxstyle='round,pad=.015',edgecolor=color,facecolor=color,alpha=.13))
        bx.text(x+w/2,y+h/2,text,ha='center',va='center',fontsize=10)
    box(.19,.76,.62,.13,'Signed relative-staple mark','#777777')
    for x in (.24,.76): bx.annotate('',xy=(x,.57),xytext=(.5,.76),arrowprops={'arrowstyle':'->','color':'0.4'})
    box(.015,.38,.45,.19,'Orthogonal paired contact\nzero mean outside either probe\ncontrolled variance','#16869a')
    box(.535,.38,.45,.19,'Remaining mark\nincludes coherent retained means\ninfrared bound still needed','#bd7545')
    for x in (.24,.76): bx.annotate('',xy=(x,.2),xytext=(x,.38),arrowprops={'arrowstyle':'->','color':'0.4'})
    bx.text(.24,.13,'Separated marked\nkernel: exactly zero',ha='center',va='center',color='#16869a',fontsize=10)
    bx.text(.76,.13,'Surviving physical\nmarked kernel',ha='center',va='center',color='#a35629',fontsize=10)
    fig.savefig(path,dpi=160)


if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('relative_staple_contact.png'))
