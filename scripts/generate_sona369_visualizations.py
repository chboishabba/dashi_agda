"""DASHI mathematical visualization. No generative images.
Sona cultural prior art: Cokwe/Lunda and neighbouring practitioners.
Rabbit schematic: existing dashi_agda PR 1572, scripts/check_sona369_rabbit_roundtrip.py;
Gerdes, Geometria Sona de Angola vol 1 ch 3 figs 30–34; not a source-image trace.
Chemistry: classical tetrahedral stereochemistry; physics: standard 3-site
Peierls/tight-binding ring. New contribution: comparative observer diagrams.
"""
from collections import defaultdict, Counter
from itertools import product, combinations
from math import atan2
from pathlib import Path
import numpy as np
from shapely.geometry import LineString, Point
from shapely.ops import unary_union, polygonize
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.patches import Polygon, FancyArrowPatch
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

OUT=Path(__file__).resolve().parent
BG='#f8f4e9'; INK='#182e32'; GREEN='#21836d'; RUST='#bf5b36'; BLUE='#4566a0'; GOLD='#c69533'; MUTED='#677575'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':11,'text.color':INK,'axes.labelcolor':INK,'axes.edgecolor':MUTED,'xtick.color':MUTED,'ytick.color':MUTED,'figure.facecolor':BG,'axes.facecolor':BG,'svg.fonttype':'none'})
Q=[[(10,0),(3,-6),(-4,-7),(-8,-3),(-8,3),(-4,7),(3,6),(10,0)],[(10,0),(16,-6),(22,-8),(28,-4),(28,3),(20,10)],[(10,0),(20,10)],[(20,10),(10,20)],[(-12,20),(-6,14),(0,13),(5,16),(10,20)],[(-12,20),(-6,26),(0,27),(5,24),(10,20)],[(10,20),(20,30)],[(20,10),(30,20)],[(20,30),(30,20)],[(-12,20),(-18,10),(-20,0),(-19,-10),(-13,-18),(0,-21),(15,-20),(28,-17),(40,-12)]]
def rot(p,k):
    x,y=p
    for _ in range(k): x,y=60-y,x
    return x,y
BASE=[list(map(lambda p:rot(p,k),q)) for k in range(4) for q in Q]
SITES=[(30,40),(30,20),(40,30),(20,30)] # B,C,D,E
GOOD=['vertical','vertical','horizontal','horizontal']
LABELS={'A':(30,30),'B':(50,50),'C':(10,10),'D':(50,10),'E':(10,50)}
def edit(lines,center,kind):
    x,y=center; out=[]; ends=[]
    for q in lines:
        q=list(q)
        for idx,adj in [(0,1),(-1,-2)]:
            if q[idx]==center:
                dx=q[adj][0]-x;dy=q[adj][1]-y
                q[idx]=(x+(3 if dx>0 else -3),y+(3 if dy>0 else -3));ends.append(q[idx])
        out.append(q)
    assert len(ends)==4 and len(set(ends))==4
    axis=0 if kind=='vertical' else 1
    for v in (-3,3):out.append([p for p in ends if p[axis]==center[axis]+v])
    return out

def geometry(t):
    lines=BASE
    for x,p,g in zip(t,SITES,GOOD):
        if x: lines=edit(lines,p,g if x==1 else ('horizontal' if g=='vertical' else 'vertical'))
    return lines

def circuits(lines):
    inc=defaultdict(list)
    for i,q in enumerate(lines):
        for end in (0,1):
            p=q[0] if end==0 else q[-1];a=q[1] if end==0 else q[-2]
            inc[p].append((atan2(a[1]-p[1],a[0]-p[0]),2*i+end))
    mate={}
    for p,ds in inc.items():
        assert len(ds) in (2,4),(p,ds)
        ds=sorted(ds);n=len(ds)
        for j,(_,d) in enumerate(ds):mate[d]=ds[(j+n//2)%n][1]
    unseen=set(mate); result=[]
    while unseen:
        start=min(unseen);d=start; path=[]; ids=[]
        while True:
            assert d in unseen
            unseen.remove(d);unseen.remove(d^1)
            q=lines[d//2] if d%2==0 else lines[d//2][::-1]
            path.extend(q if not path else q[1:]);ids.append(d//2)
            d=mate[d^1]
            if d==start:break
        assert path[0]==path[-1]
        result.append((path,ids))
    assert sum(len(x[1]) for x in result)==len(lines)
    return result

def analyze(t):
    lines=geometry(t); loops=circuits(lines)
    fs=list(polygonize(unary_union([LineString(q) for q in lines])))
    sig=[next((i for i,f in enumerate(fs) if f.contains(Point(p))),-1) for p in LABELS.values()]
    a=tuple(int(sig[0]==x) for x in sig[1:])
    assert a==tuple(int(x==1) for x in t),(t,a)
    assert len(loops)==1+sum(x==-1 for x in t)
    return loops,fs,sig,a

def trits(t):return '('+','.join('+' if x==1 else '−' if x==-1 else '0' for x in t)+')'
def draw(ax,t,labels=True,show_text=True,linewidth=2):
    loops,fs,sig,a=analyze(t)
    if sig[0]>=0:
        f=fs[sig[0]]
        ax.fill(*f.exterior.xy,color=GREEN,alpha=.16,zorder=0)
        for h in f.interiors:ax.fill(*h.xy,color=BG,zorder=1)
    for i,(path,_) in enumerate(loops):
        ax.plot(*np.array(path).T,color=[INK,RUST,BLUE,GOLD,GREEN][i%5],lw=linewidth,solid_capstyle='round',solid_joinstyle='round',zorder=2)
    # dots on the 4x4 grid plus five referents, derived from the coordinate model
    for x,y in product((0,20,40,60),repeat=2):ax.scatter(x,y,s=9 if labels else 5,color=INK,zorder=3)
    for j,(k,(x,y)) in enumerate(LABELS.items()):
        active=j==0 or bool(a[j-1]); ax.scatter(x,y,s=43 if labels else 20,color=GREEN if active else INK,zorder=4,edgecolor=BG,linewidth=.6)
        if labels:ax.text(x+3,y-2,k,fontsize=9,color=GREEN if active else INK,weight='bold',zorder=5)
    ax.set(xlim=(-24,84),ylim=(84,-24),aspect='equal');ax.axis('off')
    if show_text:ax.text(.5,-.015,f'{trits(t)}  ·  {len(loops)} circuit'+('s' if len(loops)!=1 else '')+'\nAccess '+''.join(str(x) for x in a),ha='center',va='top',transform=ax.transAxes,fontsize=10)
    return len(loops),a

def save(fig,name):
    fig.savefig(OUT/(name+'.png'),dpi=200,bbox_inches='tight',facecolor=BG,pad_inches=.2)
    fig.savefig(OUT/(name+'.svg'),bbox_inches='tight',facecolor=BG,pad_inches=.2)
    plt.close(fig)

def title(fig,head,sub):
    fig.text(.05,.955,head,fontsize=24,weight='bold',va='top')
    fig.text(.05,.903,sub,fontsize=11,color=MUTED,va='top')

def sona():
    states=[(0,0,0,0),(1,0,0,0),(0,1,0,0),(-1,0,0,0),(1,1,0,0),(1,1,1,1)]
    names=['01  Symmetric precursor','02  Sambálu model','03  Exchange access roles','04  Local sign inversion','05  Shared access synthesis','06  Open all four approaches']
    fig,axs=plt.subplots(2,3,figsize=(13,10.2));fig.subplots_adjust(top=.82,bottom=.105,left=.05,right=.97,wspace=.12,hspace=.35)
    title(fig,'Sona-inspired transition geometry','Six configurations generated from the same polygonal carrier • no image synthesis')
    for ax,t,name in zip(axs.flat,states,names):
        ax.set_title(name,fontsize=12,weight='bold',pad=8);draw(ax,t)
    fig.text(.05,.035,'A = mine; B = rabbit; C = lion; D = leopard; E = hyena. Green = mine-connected face and referents.\nDifferent line colours = different traced circuits. Site order B,C,D,E. New configurations are counterfactual, not traditional narratives.',fontsize=10,color=MUTED)
    save(fig,'01_sona_inversions')
    fig,axs=plt.subplots(4,4,figsize=(11,12.5));fig.subplots_adjust(top=.87,bottom=.07,left=.045,right=.96,wspace=.12,hspace=.24)
    title(fig,'Sixteen monolinear worlds','All 2⁴ retain/open assignments, generated by local geometric smoothing. No split operations.')
    for ax,t in zip(axs.flat,product((0,1),repeat=4)):
        draw(ax,t,labels=False,show_text=False,linewidth=1.5)
        ax.set_title('Access '+''.join(map(str,t)),fontsize=10,pad=0)
    fig.text(.05,.025,'Each drawing has exactly one traced circuit. The access vector distinguishes the 16 geometries.\nSchematic model based on Gerdes’s reconstruction; not 16 newly discovered cultural stories.',fontsize=10,color=MUTED)
    save(fig,'02_sona_novel_atlas')
    hist=Counter(len(analyze(t)[0]) for t in product((-1,0,1),repeat=4));assert hist=={1:16,2:32,3:24,4:8,5:1}; print('Sona 81/81',hist)

def chemistry():
    # tetrahedral labelled substituents; central atom at origin; not a calculated molecule.
    P=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    M=np.diag([-1,1,1]); R=np.array([[0,0,1],[1,0,0],[0,1,0]])
    def chi(p):return int(round(np.linalg.det((p[:3]-p[3]).T)))
    def distances(p):return [int(np.dot(p[i]-p[j],p[i]-p[j])) for i,j in combinations(range(4),2)]
    assert chi(P@M)==-chi(P) and chi(P@R)==chi(P)
    assert distances(P)==distances(P@M)==distances(P@R)==[8]*6
    fig=plt.figure(figsize=(13,5.6));title(fig,'Chemistry: handedness is retained information','Ideal labelled tetrahedral stereocentre • exact integer coordinates • classical stereochemical example')
    cols=[RUST,BLUE,GREEN,GOLD]
    for i,(p,name) in enumerate([(P,'Original'),(P@R,'Proper rotation'),(P@M,'Spatial reflection')]):
        ax=fig.add_subplot(1,3,i+1,projection='3d');ax.set_position([.035+i*.325,.16,.3,.63]);ax.set_proj_type('ortho');ax.view_init(elev=18,azim=32)
        faces=[[p[a] for a in face] for face in combinations(range(4),3)]
        ax.add_collection3d(Poly3DCollection(faces,facecolors=BLUE,edgecolors=MUTED,linewidths=.7,alpha=.08))
        for j,v in enumerate(p):
            ax.plot([0,v[0]],[0,v[1]],[0,v[2]],color=INK,lw=2);ax.scatter(*v,s=130,color=cols[j],depthshade=False);ax.text(*(v*1.22),str(j+1),color=cols[j],weight='bold',fontsize=13)
        ax.scatter(0,0,0,s=85,color=INK,depthshade=False);ax.set(xlim=(-1.6,1.6),ylim=(-1.6,1.6),zlim=(-1.6,1.6));ax.set_box_aspect((1,1,1));ax.set_axis_off();ax.set_title(name+'\nχ = '+str(chi(p)),fontsize=13,weight='bold',pad=-1)
    fig.text(.05,.07,'All six squared inter-ligand distances = 8 in every panel.  χ = det[v₁−v₄, v₂−v₄, v₃−v₄].\nReflection reverses the orientation; a proper rotation does not. Distinct ligand identities are assumed; no absolute R/S assignment is made.',fontsize=10,color=MUTED)
    save(fig,'03_tetrahedral_chirality');print('chirality:',chi(P),chi(P@R),chi(P@M),'distances',distances(P))

def physics():
    # Uniform three-site hopping with a gauge-invariant total loop phase.
    theta=np.linspace(0,2*np.pi,361);E=np.array([-2*np.cos((theta+2*np.pi*k)/3) for k in range(3)])
    for f in theta:
        H=np.zeros((3,3),complex)
        for j in range(3):H[(j+1)%3,j]=-np.exp(1j*f/3);H[j,(j+1)%3]=-np.exp(-1j*f/3)
        assert np.allclose(np.linalg.eigvalsh(H),np.sort([-2*np.cos((f+2*np.pi*k)/3) for k in range(3)]))
        D=np.diag(np.exp(1j*np.array([.4,-.7,1.1])));assert np.allclose(np.linalg.eigvalsh(D@H@D.conj().T),np.linalg.eigvalsh(H))
    fig=plt.figure(figsize=(12,7.4));title(fig,'Physics: one loop, different holonomy','Three-site tight-binding ring • hopping magnitude J = 1 • U(1) phase, not a Yang–Mills continuum claim')
    pts=np.array([[0,1],[-np.sqrt(3)/2,-.5],[np.sqrt(3)/2,-.5]])
    for i,f in enumerate([0,2*np.pi/3,4*np.pi/3]):
        ax=fig.add_axes([.06+i*.31,.49,.26,.32]);ax.set_aspect('equal');ax.axis('off')
        for j in range(3):
            a,b=pts[j],pts[(j+1)%3];ax.add_patch(FancyArrowPatch(a,b,arrowstyle='-|>',mutation_scale=15,shrinkA=13,shrinkB=13,connectionstyle='arc3,rad=.18',lw=2,color=BLUE))
            m=(a+b)/2*1.25;ax.text(*m,'eⁱᵅ',ha='center',va='center',fontsize=12,color=BLUE)
        ax.scatter(*pts.T,s=100,color=INK);ax.text(0,0,'W = '+['1','ω','ω²'][i],ha='center',va='center',fontsize=16,weight='bold');ax.set(xlim=(-1.3,1.3),ylim=(-1.0,1.3));ax.set_title(['Φ = 0','Φ = 2π/3','Φ = 4π/3'][i],fontsize=13,weight='bold')
    ax=fig.add_axes([.11,.15,.81,.30]);
    for k,c in enumerate([GREEN,RUST,BLUE]):ax.plot(theta/np.pi,E[k],color=c,lw=2,label=f'k={k}')
    for f in [0,2/3,4/3]:ax.axvline(f,color=MUTED,alpha=.4,ls=':')
    ax.set(xlabel='Total loop phase Φ / π',ylabel='Energy / J',xlim=(0,2));ax.legend(frameon=False,ncol=3,loc='upper center');ax.spines[['top','right']].set_visible(False);ax.grid(axis='y',alpha=.15)
    fig.text(.06,.04,'W = ∏ exp(iαⱼ) = exp(iΦ). Local gauge rephasing preserves W and the spectrum.\nChanging Φ can alter the spectrum without changing connectivity. Global wavefunction phase alone cannot do this.',fontsize=10,color=MUTED)
    save(fig,'04_ring_holonomy');print('361/361 spectral comparisons and gauge rephasings passed')

if __name__=='__main__':sona();chemistry();physics()
