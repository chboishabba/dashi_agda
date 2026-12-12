from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Circle
from itertools import product

def render(destination):
    fig, axs = plt.subplots(1, 3, figsize=(12, 4.3), layout='constrained')
    titles = ['1. Same coarse view', '2. Look at colour only', '3. Test path clearance']
    messages = ['All four worlds remain possible.\nThe safe decision is not determined.',
                'Colour splits the worlds, but each\ncolour still permits opposite decisions.',
                'Each clearance result fixes the decision.\nColour remains unresolved and retained.']
    for i, ax in enumerate(axs):
        ax.set_title(titles[i], fontsize=13, weight='bold')
        ax.set_xlim(-.1, 2.1); ax.set_ylim(-.55, 2.4); ax.axis('off')
        for blocked, tint in product((0, 1), repeat=2):
            x, y = tint+.5, 1.65-blocked
            ax.add_patch(Rectangle((x-.43,y-.34),.86,.68,facecolor='#e8eff9' if tint==0 else '#fff1d7',edgecolor='#929292'))
            ax.plot([x-.3,x+.3],[y,y],color='#555',lw=1)
            ax.add_patch(Circle((x-.25,y),.075,color='#1a6888'))
            if blocked: ax.add_patch(Rectangle((x+.02,y-.15),.09,.30,color='#b34432'))
            ax.text(x,y-.27,'detour' if blocked else 'advance',ha='center',fontsize=9)
        boxes = [[(.03,.25,1.94,1.8)],[(.03,.25,.94,1.8),(1.03,.25,.94,1.8)],[(.03,.25,1.94,.8),(.03,1.25,1.94,.8)]][i]
        for x,y,w,h in boxes:
            ax.add_patch(Rectangle((x,y),w,h,fill=False,ec='#166b52' if i==2 else '#333',lw=2,ls='--'))
        ax.text(1,-.1,messages[i],ha='center',va='center',fontsize=10)
    fig.suptitle('A fly learns what to check, not just which action to take',fontsize=16,weight='bold')
    fig.savefig(destination,dpi=150)
    plt.close(fig)

if __name__ == '__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('destination', type=Path)
    render(p.parse_args().destination)
