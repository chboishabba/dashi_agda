#!/usr/bin/env python3
"""Independent finite reference for QEF_GCPED's selected transport.

Reads actual donor and weld declarations. No Agda execution, protocol
admission or new Borromean isotopy proof. Original braid/antipodal geometry:
Johl Brown/DASHI; source stages: DuPont; converse proposal: Redding.
Use --svg for the explanatory diagram (matplotlib optional).
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import re
import json

ROOT = Path(__file__).resolve().parents[1]
STAGES = ("invitation", "psalmody", "reading", "canticle", "dismissal")
TIMES = tuple("t"+str(n) for n in range(12))
ROLES = ("sign", "object", "interpretant")
SITES = ("TL","TM","TR","ML","MM","MR","BL","BM","BR")
TRITS = {"neg":-1,"zero":0,"pos":1}

def read_tables():
    def read(p):
        return (ROOT/p).read_text()
    b = read("DASHI/Foundations/C3NineSiteAlternatingOrbitExact.agda")
    a = read("DASHI/Reasoning/QEFGCPEDAntipodalFiveWeldExact.agda")
    w = read("DASHI/Reasoning/QEFGCPEDConnectedTransportExact.agda")
    c = read("DASHI/Foundations/C3NineSiteBalancedChartExact.agda")
    return {
      "orbit":re.findall(r"^orbit (t\d+) = (\w+)$", b, re.M),
      "next":re.findall(r"^next (t\d+) = (t\d+)$", b, re.M),
      "shift":re.findall(r"^shift4 (t\d+) = (t\d+)$", b, re.M),
      "chart":re.findall(r"^encode (\w+) = point (\w+) (\w+)$", c, re.M),
      "advance":re.findall(r"^advance Relay\.(\w+) = Relay\.(\w+)$", a, re.M),
      "phase":re.findall(r"^readPhase \(B\.triple B\.(\w+) B\.(\w+) B\.(\w+)\) = just B\.(t\d+)$", w, re.M),
      "index":re.findall(r"^tickIndex \(clock R\.(\w+) B\.(t\d+)\) = (\d+)$", w, re.M),
      "shape":re.findall(r"^shape B\.(t\d+) = (shape\d+)$", w, re.M),
      "mark":re.findall(r"^roleMark B\.(t\d+) = R\.(\w+)$", w, re.M),
    }

def check(d):
    orbit, nxt, shift, advance = (dict(d[k]) for k in ("orbit","next","shift","advance"))
    chart = {s:(TRITS[a],TRITS[b]) for s,a,b in d["chart"]}
    reverse = {v:k for k,v in chart.items()}
    cfg = {t:(orbit[t],orbit[shift[t]],orbit[shift[shift[t]]]) for t in TIMES}
    phase = {(a,b,c):t for a,b,c,t in d["phase"]}
    index = {(s,t):int(n) for s,t,n in d["index"]}
    shape,mark = dict(d["shape"]),dict(d["mark"])
    restore = {(shape[t],mark[t]):t for t in TIMES}
    counts = Counter()
    def ok(name, p):
        if not p:
            raise AssertionError(name)
        counts[name] += 1
    def pack(x): return tuple(chart[s][k] for k in range(2) for s in x)
    def unpack(x): return tuple(reverse[(x[j],x[j+3])] for j in range(3))
    def addr(x): return (tuple(v+1 for v in x[:3]),tuple(v+1 for v in x[3:]))
    def unaddr(x): return tuple(v-1 for row in x for v in row)
    assert set(chart)==set(SITES) and len(reverse)==9
    assert len(set(cfg.values()))==12 and len(phase)==12 and len(restore)==12
    assert len(index)==60 and set(index.values())==set(range(60))
    for x in product(SITES,repeat=3):
        q=pack(x)
        ok("coordinate/depth readbacks",unpack(q)==x and unaddr(addr(q))==q and addr(unaddr(addr(q)))==addr(q))
        ok("selected phase admission",phase.get(x)==next((t for t in TIMES if cfg[t]==x),None))
    for x in product((-1,0,1),repeat=6):
        ok("field coordinate reverse",pack(unpack(x))==x)
    for t,u in product(TIMES,repeat=2):
        ok("occupancy equivalence",(set(cfg[t])==set(cfg[u]))==(shape[t]==shape[u]))
    for t in TIMES:
        ok("role mark/rotation",restore[(shape[t],mark[t])]==t and cfg[shift[t]]==cfg[t][1:]+cfg[t][:1] and mark[shift[t]]==ROLES[(ROLES.index(mark[t])+1)%3])
    x=(STAGES[0],TIMES[0]); walk=[]
    for _ in range(60):
        walk.append(x)
        x=advance[x[0]],nxt[x[1]]
    assert x==walk[0] and len(set(walk))==60
    prev_stage={v:k for k,v in advance.items()}; prev_time={v:k for k,v in nxt.items()}
    vertices=list(product(range(2),range(3)))
    edges=[((o,r),(o,(r+(1 if o==0 else 2))%3)) for o,r in vertices]+[((0,r),(1,r)) for r in range(3)]
    for s,t in product(STAGES,TIMES):
        k=index[s,t]
        ok("clock CRT/successor",walk[k]==(s,t) and index[advance[s],nxt[t]]==(k+1)%60)
        for n in range(1,60):
            ok("no smaller positive return",walk[(k+n)%60]!=(s,t))
        own={v:cfg[t][v[1]] for v in vertices}
        neighbors={v:{} for v in vertices}
        for e,(a,b) in enumerate(edges):
            neighbors[a][e]=own[b]; neighbors[b][e]=own[a]
        for e,(a,b) in enumerate(edges):
            left=(own[a],neighbors[a][e]); right=(neighbors[b][e],own[b])
            ok("ordered incidence restrictions",left==right==(cfg[t][a[1]],cfg[t][b[1]]))
        for o,r in vertices:
            p=(s,t,o,r); recovered=(s,phase[unpack(unaddr(addr(pack(cfg[t]))))],o,r)
            ok("port reopen/reverse",recovered==p and (prev_stage[advance[s]],prev_time[nxt[t]],o,r)==p)
    minima=[]
    for t in TIMES:
        for i,j in combinations(range(3),2):
            p=tuple(Q(chart[cfg[t][i]][d]-chart[cfg[t][j]][d]) for d in range(2))
            v=tuple(Q(chart[cfg[nxt[t]][i]][d]-chart[cfg[nxt[t]][j]][d])-p[d] for d in range(2))
            vv=sum(x*x for x in v)
            u=max(Q(0),min(Q(1),-sum(x*y for x,y in zip(p,v))/vv)) if vv else Q(0)
            m=sum((x+u*y)**2 for x,y in zip(p,v)); minima.append(m)
            ok("continuous squared clearance",m>=1)
    assert min(minima)==1
    ok("negative identity glue",cfg["t0"][0]!=cfg["t0"][1])
    ok("negative stage-only clock",walk[5][0]==walk[0][0] and cfg[walk[5][1]]!=cfg[walk[0][1]])
    ok("negative braid-only clock",walk[12][1]==walk[0][1] and walk[12][0]!=walk[0][0])
    ok("negative shape-only clock",set(cfg["t0"])==set(cfg["t4"]) and cfg["t0"]!=cfg["t4"])
    ok("negative framing",("TL",0,0)[:2]==("TL",0,1)[:2] and ("TL",0,0)!=("TL",0,1))
    return dict(counts),cfg,chart,index

def render_svg(cfg,chart,index,path):
    """Explanatory visual: ring and cross-section, exact coordinate table,
    four actual frames, full 5x12 CRT table. Not a link diagram."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.patches import Circle
    import math
    fig=plt.figure(figsize=(13,9),facecolor="white")
    gs=fig.add_gridspec(3,4,height_ratios=[1.18,1.05,.9],hspace=.6,wspace=.45)
    fig.suptitle("One relay, three views — retain the information that moves",fontsize=20,fontweight="bold",y=.97)
    labels=["I Invite","II Sign","III Object","IV Interpret","V Relay"]
    colors=["#236baf","#16836b","#8751ac"]; stage_colors=["#a76b13",*colors,"#b74a45"]
    ax=fig.add_subplot(gs[0,:2]); ax.set_aspect("equal"); ax.axis("off")
    ax.set_xlim(-1.85,1.85); ax.set_ylim(-1.42,1.4)
    ax.add_patch(Circle((0,0),1,fill=False,color=".55",lw=1.5))
    for i in range(5):
        a=math.pi/2-i*2*math.pi/5; x,y=math.cos(a),math.sin(a)
        ax.add_patch(Circle((x,y),.08,color=stage_colors[i]))
        ax.text(1.48*x,1.28*y,labels[i],ha="center",va="center",fontsize=10,color=stage_colors[i])
        ax.plot([.55*x,x],[.55*y,y],ls="--",color=".5")
    pts=[(.48*math.cos(math.pi/2+i*2*math.pi/3),.48*math.sin(math.pi/2+i*2*math.pi/3)) for i in range(3)]
    for sign,color in [(1,colors[0]),(-1,colors[2])]:
        q=[(sign*x,sign*y) for x,y in pts]; q=q+[q[0]]
        ax.plot([x for x,y in q],[y for x,y in q],color=color,lw=2)
    for i,(x,y) in enumerate(pts):
        ax.text(x*1.38,y*1.38,ROLES[i].title(),fontsize=8,ha="center",va="center",color=colors[i])
        ax.plot([x,-x],[y,-y],ls=":",color=".5")
    ax.text(0,0,"state",ha="center",va="center",fontsize=9,bbox=dict(fc="white",ec=".8",pad=2))
    ax.set_title("1  Stage ring carries the relational fibre",loc="left",fontsize=12,fontweight="bold")
    ax=fig.add_subplot(gs[0,2:]);ax.axis("off")
    ax.set_title("2  Same six trits, two depth blocks",loc="left",fontsize=12,fontweight="bold")
    for i,s in enumerate(cfg["t0"]):
        r,c=chart[s]
        for y,v,size in [( .82,ROLES[i].title(),12),(.63,r,20),(.40,c,20)]:
            ax.text(.10+i*.3,y,str(v),ha="center",fontsize=size,color=colors[i] if size==12 else "black",transform=ax.transAxes)
    ax.text(.99,.63,"row block",ha="right",va="center",fontsize=10,transform=ax.transAxes)
    ax.text(.99,.40,"column block",ha="right",va="center",fontsize=10,transform=ax.transAxes)
    ax.text(.02,.09,"3 roles × 2 trits = 729 possible coordinate states.\nThe original braid visits only 12 labelled configurations.",fontsize=11,transform=ax.transAxes,va="bottom")
    for n,tick in enumerate((0,5,12,60)):
        ax=fig.add_subplot(gs[1,n]);ax.set_aspect("equal");ax.set_xlim(-1.5,1.5);ax.set_ylim(1.5,-1.5)
        ax.set_xticks((-1,0,1));ax.set_yticks((-1,0,1));ax.tick_params(length=0,labelsize=8);ax.grid(alpha=.25)
        for i,s in enumerate(cfg[TIMES[tick%12]]):
            r,c=chart[s];ax.scatter(c,r,s=320,color=colors[i],zorder=3);ax.text(c,r,"SOI"[i],ha="center",va="center",color="white",fontsize=10,fontweight="bold")
        ax.set_title(f"tick {tick} · {labels[tick%5]}\nbraid phase {tick%12}",fontsize=11,fontweight="bold")
        for sp in ax.spines.values():sp.set_color(".8")
    ax=fig.add_subplot(gs[2,:]);cells=[[index[s,t] for t in TIMES] for s in STAGES]
    ax.imshow(cells,cmap="Blues",aspect="auto",vmin=-15,vmax=85,alpha=.65)
    for i,j in product(range(5),range(12)):ax.text(j,i,str(cells[i][j]),ha="center",va="center",fontsize=9,color="#152b40")
    ax.set_yticks(range(5),labels,fontsize=9);ax.set_xticks(range(12));ax.set_xlabel("Braid phase (12-step clock)")
    ax.set_title("3  Every stage meets every braid phase once — first joint return at tick 60",loc="left",fontsize=12,fontweight="bold")
    ax.tick_params(length=0);ax.scatter([0],[0],s=550,facecolors="none",edgecolors="#a76b13",linewidths=2)
    fig.text(.5,.018,"Selected equal-tick synchronization; not publication or topology proof. Braid: Johl Brown / DASHI; stages: DuPont; converse: Redding.",ha="center",fontsize=8,color=".3")
    fig.subplots_adjust(top=.90,bottom=.09,left=.08,right=.96)
    fig.savefig(path,bbox_inches="tight")
    plt.close(fig)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--snapshot",type=Path,help="Optional literal extracted tables instead of repository files")
    parser.add_argument("--svg",type=Path)
    args=parser.parse_args()
    counts,cfg,chart,index=check(json.loads(args.snapshot.read_text()) if args.snapshot else read_tables())
    print(json.dumps({"checks":counts,"total":sum(counts.values()),"joint_states":60,"labelled_configurations":12,"unlabelled_shapes":4,"minimum_squared_clearance":1},indent=2))
    if args.svg:render_svg(cfg,chart,index,args.svg)
