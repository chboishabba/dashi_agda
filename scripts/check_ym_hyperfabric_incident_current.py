"""TG151 exact finite orientation and conditional-link controls; no Haar integration."""
from fractions import Fraction as F
from itertools import product
from random import Random
from pathlib import Path
from runpy import run_path

# Reuse TG150's literal noncommuting temporal-frame and plaquette geometry.
base = run_path(str(Path(__file__).with_name('check_ym_hyperfabric_local_swap.py')))
mul, inv, word, action, align, switch, Q = (base[k] for k in ('mul','inv','word','action','align','switch','Q'))
X,Z,Y,N,edges,faces = (base[k] for k in ('X','Z','Y','N','edges','faces'))
loops=faces+(((0,1),(1,1),(6,1),(3,-1),(2,-1),(4,-1)),)
weights=(F(2),F(-3),F(5,2))
checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def half(a,b,s): return tuple(F(x+s*y,2) for x,y in zip(a,b))
def flip(mask,e): return mask^(1<<e)
def char(i,mask): return (-1)**((i&mask).bit_count())
def mark(U,t):
    return sum(c*word(*(U[t][e] if s==1 else inv(U[t][e]) for e,s in loop))[0] for c,loop in zip(weights,loops))

def coeffs(U,T):
    m,d=zip(*( (half(x,y,1),half(x,y,-1)) for x,y in (align(U,T,e) for e in range(7))))
    c={}
    for w,loop in zip(weights,loops):
        for bits in product((0,1),repeat=len(loop)):
            i=sum(b<<e for (e,s),b in zip(loop,bits))
            xs=[(d if b else m)[e] for (e,s),b in zip(loop,bits)]
            h=w*word(*(q if s==1 else inv(q) for q,(e,s) in zip(xs,loop)))[0]
            c[i]=c.get(i,F(0))+h
    return c

def currents(c,mask):
    odd=[F(0)]*7; even=[F(0)]*7
    for i,h in c.items():
        k=i.bit_count()
        if not k: continue
        v=h*char(i,mask)/k
        for e in range(7):
            if i>>e&1:
                if k%2: odd[e]+=v
                else: even[e]+=2*v
    return odd,even

def set_aligned(U,T,e,x,y):
    V=[list(row) for row in U]; a,b=edges[e]
    V[X][e]=word(T[X][a],x,inv(T[X][b]))
    V[Y][e]=word(inv(T[Z][a]),y,T[Z][b])
    return V

rng=Random(151)
for seed in range(8):
    U=[[rng.choice(Q) for _ in edges] for _ in range(N)]
    T=[[rng.choice(Q) for _ in range(6)] for _ in range(N)]
    c=coeffs(U,T); rows=[]
    for mask in range(128):
        W=switch(U,T,{e for e in range(7) if mask>>e&1})
        x,y,z=mark(W,X),mark(W,Y),mark(W,Z)
        ro,re=currents(c,mask)
        v=(x-y)/2; a=x+y-2*z; a0=2*(c.get(0,0)-z)
        check(sum(ro)==v); check(sum(re)+a0==a)
        rows.append((F(1,2**action(W,T)),v,a,a0,ro,re))
    nv=na=nj=ne=F(0)
    for mask,(p,v,a,a0,ro,re) in enumerate(rows):
        nv+=p*v; na+=p*a
        jo=je=F(0)
        for e in range(7):
            q,_,_,_,rro,rre=rows[flip(mask,e)]
            check(ro[e]==-rro[e]); check(re[e]==-rre[e])
            tau=(p-q)/(p+q); jo+=tau*ro[e]; je+=tau*re[e]
        nj+=p*jo; ne+=p*(a0+je)
    check(nv==nj); check(na==ne)
    # Exact joint conditional law of the two selected endpoint links.
    e=seed%7; x0,y0=align(U,T,e)
    def sx(x): return action(set_aligned(U,T,e,x,y0),T)
    def sy(y): return action(set_aligned(U,T,e,x0,y),T)
    px={x:F(1,2**sx(x)) for x in Q}; py={y:F(1,2**sy(y)) for y in Q}
    nx=sum(px.values()); ny=sum(py.values())
    meanx=tuple(sum(px[x]*x[i] for x in Q)/nx for i in range(4))
    meany=tuple(sum(py[y]*y[i] for y in Q)/ny for i in range(4))
    md=half(meanx,meany,-1)
    # Evaluate local duals by varying d_e along the quaternion basis.
    dualo=[]; duale=[]; bx=[]; by=[]
    for i in range(4):
        x=tuple(int(j==i) for j in range(4)); y=tuple(-t for t in x)
        r,s=currents(coeffs(set_aligned(U,T,e,x,y),T),0)
        dualo.append(r[e]); duale.append(s[e]); bx.append(F(sx(y)-sx(x),2)); by.append(F(sy(y)-sy(x),2))
    vo=ve=to=te=F(0)
    for x,y in product(Q,repeat=2):
        W=set_aligned(U,T,e,x,y); Wp=set_aligned(U,T,e,y,x)
        check(action(W,T)-sx(x)-sy(y)+action(U,T)==0)
        delta=action(Wp,T)-action(W,T)
        check(delta==dot(tuple(a-b for a,b in zip(x,y)),tuple(a-b for a,b in zip(bx,by))))
        r,s=currents(coeffs(W,T),0); d=half(x,y,-1)
        check(r[e]==dot(d,dualo)); check(s[e]==dot(d,duale))
        p=px[x]*py[y]/(nx*ny); q=px[y]*py[x]/(nx*ny); tau=(p-q)/(p+q)
        vo+=p*r[e]; ve+=p*s[e]; to+=p*tau*r[e]; te+=p*tau*s[e]
    check(vo==to==dot(md,dualo)); check(ve==te==dot(md,duale))

# Raw-vs-padded scale guard: exact stationary-periodic binary model.
for lam in (F(1,2),F(3,4),F(9,10)):
    old=F(0)
    for l in range(1,16):
        L=2*l+2; z=1+lam**(2*L)
        ell=(1-lam**2)*(1-lam**(2*L-2))/(2*z)
        vv=(1-lam**2)**2*2*lam**(2*l)/(4*z)
        ratio=ell/vv
        check(ratio>old); old=ratio
        check(vv<=ell)
print(f'{checks} TG151 exact rational/group assertions PASS')
