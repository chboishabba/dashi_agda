"""TG89. Finite geometry, noncommuting transport, conditional moments and score."""
from collections import Counter
from itertools import product
from random import Random
import sympy as s
from fractions import Fraction as R
import sys

rng=Random(40889)
checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

def spatial(L):
    for d in range(3):
        for p in product(*(range(0 if i==d else 1,L+1) for i in range(3))):
            yield p,d

def strip(p,d,L):
    x,y,z=p
    if d==0:
        return [(i,j,z,1) for i in range(L+1) for j in range(y)] if x==L else []
    return [(i,y,z,d) for i in range(x)]

for L in range(1,17):
    edges=list(spatial(L))
    counts=Counter(f for p,d in edges for f in strip(p,d,L))
    check(len(edges)==3*(L+1)*L**2)
    check(len(counts)<=6*L**3 and max(counts.values())<=2*L)
    check(max(len(strip(p,d,L)) for p,d in edges)<=2*L**2)
    # One separator plane per period. Link count includes outgoing time.
    check(4*(L+1)**3-len(edges)-L**3==9*L**2+12*L+4)
print('geometry',checks,flush=True)

# Quaternion group in SU(2). Signed units encoded by +/-1,...,+/-4.
def mul(a,b):
    i,j=abs(a)-1,abs(b)-1
    sign=1 if a*b>0 else -1
    if not i or not j:return sign*(1+i+j)
    if i==j:return -sign
    return sign*(7-i-j)*(1 if (j-i)%3==1 else -1)
def inv(a):return a if abs(a)==1 else -a
def dist2(a,b):return 0 if a==b else 4 if a==-b else 2
def step(p,d):return tuple(x+(d==i) for i,x in enumerate(p))
def inside(p,L):return all(1<=x<=L for x in p[:3])
def draw():return rng.choice([1,-1,2,-2,3,-3,4,-4])
def pair(L):
    outside={}
    def history():
        links={}
        def raw(p,d):
            table=links if inside(p,L) or inside(step(p,d),L) else outside
            return table.setdefault((p,d),draw())
        def frame(p):
            a=1
            if inside(p,L):
                for i in range(p[0]):a=mul(a,raw((i,)+p[1:],0))
            return a
        def link(p,d):return mul(mul(frame(p),raw(p,d)),inv(frame(step(p,d))))
        return link
    return history(),history()
def bypass(h,p,d,e):
    return mul(mul(inv(h(p,e)),h(p,d)),h(step(p,d),e))
for L in range(1,5):
    for trial in range(12):
        hs=pair(L)
        for p,d in spatial(L):
            a,b=[h(p+(1,),d) for h in hs]
            x,y=[bypass(h,p+(0,),d,3) for h in hs]
            area=strip(p,d,L)
            cost=sum(dist2(h((i+1,j,k,1),e),bypass(h,(i,j,k,1),e,0))
                     for h in hs for i,j,k,e in area)
            check(dist2(a,b)<=2*len(area)*cost)
            mismatch=abs(dist2(a,x)+dist2(b,y)-dist2(a,y)-dist2(b,x))
            check(mismatch<=4*dist2(a,b)+2*(dist2(a,x)+dist2(b,y)))
print('non-Abelian cuts',checks,flush=True)

# Exact weighted interacting histories. Q=(q,r) shared, endpoints (a,b), half spins x,y.
rows=list(product((-1,1),repeat=6))
def terms(q,a,b,x,y,r):return (a*q,b*q,a*x,x*q,a*y,y*r,a*r,b*r)
def score(z):return sum(1-i for i in terms(*z))
weights=[R(2)**(-score(z)) for z in rows]
def mean(f):return sum(w*v for w,v in zip(weights,f))/sum(weights)
def cond(f,indices):
    d={}
    for z,w,v in zip(rows,weights,f):
        key=tuple(z[i] for i in indices)
        u,t=d.get(key,(0,0))
        d[key]=(u+w*v,t+w)
    return [u/t for z in rows for u,t in [d[tuple(z[i] for i in indices)]]]
def prod(a,b):return [x*y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def dot(a,b):return mean(prod(a,b))
S=list(map(score,rows))
Q=lambda f:cond(f,[0,5])
B=lambda f:cond(f,[1,2])
F=lambda f:cond(f,[0,1,3,4,5])
K=lambda f:F(B(F(f)))
for n in range(1,21):
    v=[n*x+q+a*x for q,a,b,x,y,r in rows]
    u=[n*y+r+a*y for q,a,b,x,y,r in rows]
    c=cond(v,[0,1])
    check(B(c)==B(v))
    check(dot(c,K(c))==dot(v,u))
    check(dot(sub(c,Q(v)),K(sub(c,Q(v))))==dot(B(sub(v,Q(v))),B(sub(v,Q(v)))))
    check(dot(c,K(c))>dot(K(c),K(c)))
    dv=[x*q for q,a,b,x,y,r in rows]
    du=[y*r for q,a,b,x,y,r in rows]
    def dm(v,dv):return sub(Q(dv),sub(Q(prod(v,S)),prod(Q(v),Q(S))))
    def tangent(v,u,dv,du,S):
        return dot(v,du)+dot(dv,u)-dot(prod(v,u),S)+dot(v,u)*mean(S)
    loss=tangent(v,u,dv,du,S)-tangent(Q(v),Q(u),dm(v,dv),dm(u,du),Q(S))
    pairloss=R(0)
    qs=Q(S)
    ms=mean(S)
    for i,z in enumerate(rows):
        for j,t in enumerate(rows):
            if z[::5]!=t[::5]:continue
            w=weights[i]*weights[j]/(sum(weights)*sum(h for h,r in zip(weights,rows) if r[::5]==z[::5]))
            pairloss+=w*((dv[i]-dv[j])*(u[i]-u[j])+(du[i]-du[j])*(v[i]-v[j])
                -(v[i]-v[j])*(u[i]-u[j])*(S[i]+S[j]-qs[i]-ms))/2
    check(pairloss==loss)
print('first moment and differentiated pair',checks,flush=True)

# Signed nested switch orbit. A single score row loses at most one factor.
for k in range(2,9):
    t=s.symbols('t:'+str(k))
    for i in range(k):
        a=sum(s.prod(e)*e[i]*s.prod(1+x*y for x,y in zip(e,t)) for e in product((-1,1),repeat=k))
        check(s.expand(a-2**k*s.prod(t[:i]+t[i+1:]))==0)
print('switch orbits',checks,flush=True)
if '--plot' in sys.argv:
    import matplotlib.pyplot as plt
    from matplotlib.patches import Rectangle
    fig,(ax,b)=plt.subplots(1,2,figsize=(9,4),layout='constrained')
    L=4
    for i,j in product(range(6),repeat=2):
        for d in range(2):
            if (i,j)[d]==5:continue
            ax.plot([i,i+(d==0)],[j,j+(d==1)],color='#174368' if (j,i)[d] in (0,5) else '#aec0cc',lw=2)
    ax.add_patch(Rectangle((0,0),5,3,color='#d89938',alpha=.2))
    for j in range(1,5):ax.plot([0,4],[j,j],color='#00786b',lw=2.5)
    ax.plot([4,5],[3,3],color='#ae392c',lw=4)
    ax.set(aspect='equal',title='Axial tree and exit edge')
    ax.text(2.5,-.6,'Shading shows the exit rectangle',ha='center')
    ax.axis('off')
    for t in range(6):
        b.plot([0,4],[t,t],color='#174368',lw=2)
        if t<5:
            for x in range(5):b.plot([x,x],[t,t+1],color='#00786b' if 1<=t<=3 else '#aec0cc')
    for t in (.5,3.5):b.axhline(t,ls='--',color='#ae392c')
    b.text(2,2.3,'swap layers 1–3',ha='center',bbox={'fc':'white','ec':'none'})
    b.set(yticks=range(6),xticks=[],ylabel='Time layer',title='Temporal links follow their lower layer')
    fig.savefig('Docs/physics/figures/YMCubeChannel.png',dpi=125)

# Two neighbouring interiors with a common plane variable z. Different
# adjacent actions, bare plaquette, nonzero score correction and moving mark.
z,b=s.symbols('z b',positive=True)
pieces=[[(1+z+(i+1)*z**2,i-z) for i in (1,2)],
        [(2+i*z+z**3,2*i+z) for i in (1,3)]]
# Positive weights w(z)^b. E_i=-log w_i, full plane score b E_i.
def avg(g,w):
    return sum(x*y for x,y in zip(g,w))/sum(w)
def cov(g,h,w):
    return avg([x*y for x,y in zip(g,h)],w)-avg(g,w)*avg(h,w)
point={b:1,z:2}
def zero(expr):
    return s.simplify(s.expand_log(expr.subs(point),force=True))==0
mass=(1+z)**b
ds=-b/(1+z)
dscore=ds
for part in pieces:
    w=[f**b for f,_ in part]
    S=[-b*s.log(f) for f,_ in part]
    force=[x.diff(z) for x in S]
    mass*=sum(w)
    ds+=avg(force,w)
    dscore+=avg(force,w)-cov(S,force,w)
    mark=[g for _,g in part]
    check(zero(avg(mark,w).diff(z)-avg([g.diff(z) for g in mark],w)+cov(mark,force,w)))
check(zero(-mass.diff(z)/mass-ds))
check(zero(b*ds.diff(b)-dscore))
check(not zero(dscore-ds))
print('including shared plane derivatives PASS',checks)
