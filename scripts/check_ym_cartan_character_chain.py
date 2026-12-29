#!/usr/bin/env python3
"""Exact literal SU2 Cartan Wilson pair-chain geometry; no Haar integration."""
from fractions import Fraction as F
from itertools import product, combinations

ONE=(F(1),F(0))
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def circle(t):return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def step(x,i):return tuple(a+(j==i) for j,a in enumerate(x))
def dot(a,b):return (a&b).bit_count()%2
def span(rows):
    out={0}
    for r in rows:out|={v^r for v in out}
    return out
checks=0
def ck(x):
    global checks
    assert x
    checks+=1

def run(n):
    # Time 0 is shared near cut, time n the exterior far cut in this
    # lifted interval. Source at -n; inactive gap in the periodic torus.
    times=list(range(-n,n+1)); m=len(times); idx={t:i for i,t in enumerate(times)}
    links={((t,0,0,0),1):idx[t] for t in times}
    angles=[circle(F(i+1,32*m)) for i in range(m)]
    # A common opposite spatial link makes each endpoint plaquette energy
    # difference nonzero without modifying any chain pair coupling.
    common={((t,0,1,0),1):circle(F(1,11)) for t in (-n,n)}
    def link(x,mu,mask,rep):
        key=(x,mu)
        if key in links:
            i=links[key];z=angles[i]
            return z if ((mask>>i)&1)==rep else conj(z)
        return common.get(key,ONE)
    def face(x,mu,nu,mask,rep):
        return mul(mul(link(x,mu,mask,rep),link(step(x,mu),nu,mask,rep)),mul(conj(link(step(x,nu),mu,mask,rep)),conj(link(x,nu,mask,rep))))[0]
    # All faces touching any nonidentity link, with no artificial wrapping.
    faces=set()
    for x,mu in links.keys()|common.keys():
        for nu in range(4):
            if mu==nu:continue
            a,b=sorted((mu,nu));y=tuple(v-(i==nu) for i,v in enumerate(x))
            faces.add((x,a,b));faces.add((y,a,b))
    nonzero={}; plus=[];minus=[]
    for x,a,b in sorted(faces):
        # Walsh transform on this literal face's nontrivial pair coordinates.
        keys=[(x,a),(step(x,a),b),(step(x,b),a),(x,b)]
        ids=sorted(links[z] for z in keys if z in links)
        vals={mask:face(x,a,b,mask,0)+face(x,a,b,mask,1) for mask in (sum(((s>>j)&1)<<i for j,i in enumerate(ids)) for s in range(1<<len(ids)))}
        for u in vals:
            if not u:continue
            c=sum(v*(-1)**dot(u,mask) for mask,v in vals.items())/len(vals)
            if c:
                ck(u.bit_count()==2);ck(c>0)
                nonzero[u]=nonzero.get(u,F(0))+c
                (plus if x[0]<0 else minus).append(u)
    expected={(1<<i)|(1<<(i+1)):2*angles[i][1]*angles[i+1][1] for i in range(m-1)}
    ck(nonzero==expected)
    S=1;B=1<<n;E=1<<(m-1)
    Hplus={(int(bool(r&B)),int(bool(r&S))) for r in span(plus) if not r&~(S|B)}
    Hminus={int(bool(r&B)) for r in span(minus) if not r&~(B|E)}
    odd={b for b,e in Hplus if e}
    ck(odd=={1});ck(Hminus=={0,1});ck(bool(odd&Hminus))
    ck(not any((y&S) and not(y&E) and all(not dot(r,y) for r in nonzero) for y in range(1<<m)))
    # Each edge is indispensable; exact joint character disappears on deletion.
    for r in nonzero:ck(S|E not in span([v for v in nonzero if v!=r]))
    for t in (-n,n):
        a=face((t,0,0,0),1,2,0,0);b=face((t,0,0,0),1,2,0,1)
        ck(a!=b);ck(abs(a-b)==2*angles[idx[t]][1]*common[((t,0,1,0),1)][1])
    # Independent positive Ising edge weights as exact algebra controls for
    # the conditional Cartan law: exp(2J_i)=r_i>1.
    ratios=[F(i+3,2) for i in range(m-1)]; Z=C=F(0)
    for x in range(1<<m):
        w=F(1)
        for i,r in enumerate(ratios):
            if not dot((1<<i)|(1<<(i+1)),x):w*=r
        Z+=w;C+=w*(-1)**dot(S|E,x)
    rho=F(1)
    for r in ratios:rho*=(r-1)/(r+1)
    ck(C/Z==rho)
    # Rank-increasing edges on a forest: exact marginal auxiliary activation
    # probability is tanh(J), and the endpoint obstruction is all edges active.
    Z2=P=F(0)
    for x in range(1<<(m-1)):
        w=F(1)
        for i,r in enumerate(ratios):
            if x>>i&1:w*=(r-1)/2
        Z2+=w
        if x==(1<<(m-1))-1:P=w
    ck(P/Z2==rho)
    print('chain',2*n,'edges; joint character',odd&Hminus,'conditional correlation',rho,flush=True)

if __name__=='__main__':
    for n in range(1,6):run(n)
    print(checks,'exact controls PASS')
