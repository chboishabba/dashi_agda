#!/usr/bin/env python3
"""P.408 positive activation saturation: exact plane geometry and scalar controls.

No Monte Carlo or assertion about the size of the signed Wilson numerator.
The two panels illustrate a deterministic sufficient family of crossings and
its analytical failure bound, not configurations sampled from Yang--Mills.
Classical planar 4/8 site duality, Wilson action moments, Poisson expansion,
and Hao Shen arXiv:2611.39042 (positive two-replica plaquette activation).
"""
from fractions import Fraction as Q
from itertools import product
from collections import deque
import argparse


def crosses(w, h, occupied, horizontal, diagonal=False):
    start = [(0, y) for y in range(h)] if horizontal else [(x, 0) for x in range(w)]
    queue = deque(v for v in start if v in occupied)
    seen = set(queue)
    steps = [(dx,dy) for dx,dy in product((-1,0,1),repeat=2)
             if (dx or dy) and (diagonal or abs(dx)+abs(dy)==1)]
    while queue:
        x,y = queue.popleft()
        if (x == w-1 if horizontal else y == h-1):
            return True
        for dx,dy in steps:
            v=(x+dx,y+dy)
            if v in occupied and v not in seen:
                queue.append(v);seen.add(v)
    return False


def rectangle(root, k):
    s=2**k
    return (root+s-1, root+4*s-1, -s, s)


def join(root, k):
    s=2**k
    return (root+2*s-1, root+4*s-1, -2*s, 2*s)


def final_join(length):
    k=length.bit_length()-1;s=2**k
    return (length+s-1,4*s-1,-s,s)


def contains_horizontal_span(outer, inner):
    # Vertical crossing of inner intersects every horizontal crossing of outer.
    a,b,c,d=outer; e,f,g,h=inner
    return a<=e<=f<=b and g<=c<=d<=h


def coefficient(x):
    return 24+2/(1-x)*(7*x*x/(1-x*x)**2+2*x*x/(1-x*x))+(2*x/(1-x)**2+x/(1-x))/(1-x)


def run_checks():
    import sympy as s
    count=0; plane=0; geom=0; augmentation=0; algebra=0
    for w,h in product(range(1,5),repeat=2):
        if w*h>12: continue
        cells=list(product(range(w),range(h))); universe=set(cells)
        for mask in range(1<<len(cells)):
            occupied={v for i,v in enumerate(cells) if mask>>i&1}
            for horizontal in (False, True):
                assert crosses(w,h,occupied,horizontal) != crosses(w,h,universe-occupied,not horizontal,True)
                plane+=1
    for length in range(1,2049):
        k=length.bit_length()-1;s0=2**k
        for root in (0,length):
            for j in range(k):
                v=join(root,j)
                assert contains_horizontal_span(rectangle(root,j),v)
                assert contains_horizontal_span(rectangle(root,j+1),v)
                geom+=2
                assert v[1]-v[0]+1==2*(2**j)+1
                geom+=1
            a,b,c,d=rectangle(root,0)
            assert a<=root<=b and c<=0<=d and (b-a+1)*(d-c+1)==12
            geom+=1
        v=final_join(length)
        assert contains_horizontal_span(rectangle(0,k),v)
        assert contains_horizontal_span(rectangle(length,k),v)
        assert v[1]-v[0]+1>=s0+1
        geom+=3
    x=s.Symbol('x')
    margin=26-29*x-75*x*x+51*x**3+31*x**4-26*x**5
    d=(1-x)**3*(1+x)**2
    assert s.cancel((50-coefficient(x))*d-margin)==0
    algebra+=1
    bern=[26,231,733,985,487,8]
    # 32*margin has a positive expansion in t=2x, 1-t.
    bc=[832,3696,5864,3940,974,8]
    assert s.expand(32*margin-sum(c*(2*x)**k*(1-2*x)**(5-k) for k,c in enumerate(bc)))==0
    algebra+=1
    for den in range(2,64):
        for i in range(den//2+1):
            q=Q(i,den)
            assert coefficient(q)<=50
            assert coefficient(q)>=24
            algebra+=2
    # Exact finite nonproduct outer law, nonnegative per-site degree weights.
    # Conditioning ALL degrees <=N must equal the locally truncated joint law.
    # This verifies finite disintegration algebra, not the infinite Poisson law.
    for k in range(1,5):
        configs=list(product(range(2),repeat=k)); degrees=list(product(range(3),repeat=k))
        weights={(u,dg):(1+sum(u)**2)*prodq(Q((1+ui)*(di+1),1+di*di) for ui,di in zip(u,dg))
                 for u in configs for dg in degrees}
        z=sum(weights.values())
        for N in range(3):
            retained={key:w for key,w in weights.items() if max(key[1])<=N}
            zr=sum(retained.values())
            for u in configs:
                direct=(1+sum(u)**2)*prodq(sum(Q((1+ui)*(di+1),1+di*di) for di in range(N+1)) for ui in u)
                assert sum(w for (uu,dg),w in retained.items() if uu==u)==direct
                augmentation+=1
            tv=sum(abs(w/z-(retained[key]/zr if key in retained else 0)) for key,w in weights.items())/2
            assert tv==1-zr/z
            augmentation+=1
    count=plane+geom+augmentation+algebra
    print(f'{count} exact assertions passed: planar duality {plane}; dyadic gluing {geom}; augmentation {augmentation}; scalar {algebra}')


def prodq(items):
    out=Q(1)
    for item in items:out*=item
    return out


def draw(path):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.patches import Rectangle
    fig,axs=plt.subplots(2,1,figsize=(12,8),layout='constrained',gridspec_kw={'height_ratios':[1.4,1]})
    ax=axs[0]; length=12;k=length.bit_length()-1
    for j,root in enumerate((0,length)):
        color=('tab:blue','tab:orange')[j]
        for i in range(k+1):
            a,b,c,d=rectangle(root,i)
            ax.add_patch(Rectangle((a,c),b-a,d-c,fill=False,edgecolor=color,linewidth=1.4,alpha=.75))
            ax.annotate('',xy=(b,0.15 if j else -.15),xytext=(a,0.15 if j else -.15),arrowprops={'arrowstyle':'->','color':color,'lw':1.7})
        for i in range(k):
            a,b,c,d=join(root,i)
            ax.annotate('',xy=((a+b)/2,d),xytext=((a+b)/2,c),arrowprops={'arrowstyle':'->','color':'0.35','lw':1.0,'alpha':.65})
    a,b,c,d=final_join(length)
    ax.add_patch(Rectangle((a,c),b-a,d-c,facecolor='tab:green',alpha=.12,edgecolor='tab:green',linewidth=2))
    ax.annotate('',xy=((a+b)/2,d),xytext=((a+b)/2,c),arrowprops={'arrowstyle':'->','color':'tab:green','lw':2.5})
    ax.scatter([0,length],[0,0],c='black',zorder=6)
    ax.text(0,-2,'Left mark',ha='left');ax.text(length,-2,'Right mark',ha='left')
    ax.text((a+b)/2,d+.4,'Final shared crossing',color='tab:green',ha='center')
    ax.set(xlim=(-2,length+4*2**k+1),ylim=(-2**k-1,2**k+2),xlabel='Time direction (plaquette steps)',ylabel='One spatial direction',title='A sufficient family of plane crossings connects two fixed local marks')
    ax.set_aspect('equal');ax.grid(alpha=.14)
    ax.text(.01,.01,'Horizontal crossings (blue/orange) meet vertical crossings (grey/green).\nThe rectangles grow geometrically, so the error budget does not grow with separation.',transform=ax.transAxes,fontsize=10,va='bottom',bbox={'facecolor':'white','alpha':.95,'edgecolor':'none'})
    ax=axs[1];qs=[10**(-4+i*3/200) for i in range(201)]
    ax.plot(qs,[max(0,1-50*q) for q in qs],label='Proved lower bound: max(0, 1 − 50q)')
    ax.axvline(1/16,ls=':',label='Proof domain q ≤ 1/16')
    ax.set(xscale='log',xlabel='Upper bound q on joint inactivity per plaquette',ylabel='Lower bound on connection probability',ylim=(-.03,1.05),title='Raw activation becomes connected, not sparse, as the coupling grows')
    ax.grid(alpha=.2);ax.legend(loc='lower left')
    fig.suptitle('P.408 — why unsigned positive activation cannot pay physical decay',fontsize=16,weight='bold')
    fig.savefig(path,dpi=160)


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--plot');args=parser.parse_args();run_checks()
    if args.plot:draw(args.plot)
