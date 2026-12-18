"""TG160 finite rational checks of the hybrid block martingale weld.
The binary block endpoint law is a diagnostic, not a compact-simple Wilson law.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import prod
from functools import lru_cache

rng = Random(160)
checks = 0

def check(x):
    global checks
    assert x
    checks += 1

def sqrle(a, b):
    return a >= 0 and b >= 0 and a*a <= b

def pnorm(xs):
    z = sum(xs)
    return tuple(Q(x, z) for x in xs)

# Conditional independent endpoint-pair blocks. The exterior is allowed to
# choose correlated laws and arbitrary mark coefficients. Full pair histories
# share that exterior, but the blocks are independent only conditional on it.
def fixture(m):
    words = list(product(range(2), repeat=m))
    states = list(product(range(4), repeat=m))
    laws = [pnorm([rng.randrange(1, 10) for _ in range(4)]) for _ in range(m)]
    fs = {w: Q(rng.randrange(-6, 7), rng.randrange(1, 4)) for w in words}
    gs = {w: Q(rng.randrange(-6, 7), rng.randrange(1, 4)) for w in words}
    px = [(p[0]+p[1],p[2]+p[3]) for p in laws]
    py = [(p[0]+p[2],p[1]+p[3]) for p in laws]
    xy = {z:(tuple(s//2 for s in z),tuple(s%2 for s in z)) for z in states}
    wt = {z:prod(p[s] for p,s in zip(laws,z)) for z in states}
    check(sum(wt.values()) == 1)
    @lru_cache(None)
    def mean(side, prefix):
        j=len(prefix)
        values, marg=(fs,px) if side==0 else (gs,py)
        return sum(values[prefix+v]*prod(p[s] for p,s in zip(marg[j:],v))
                   for v in product(range(2),repeat=m-j))
    def diffs(side,x):
        return [mean(side,x[:j+1])-mean(side,x[:j]) for j in range(m)]
    cov=sum(wt[z]*fs[x]*gs[y] for z,(x,y) in xy.items())-mean(0,())*mean(1,())
    vf=sum(wt[z]*(fs[x]-mean(0,()))**2 for z,(x,y) in xy.items())
    vg=sum(wt[z]*(gs[y]-mean(1,()))**2 for z,(x,y) in xy.items())
    ms=[sum(wt[z]*diffs(side,xy[z][side])[j]**2 for z in states) for side in range(2) for j in range(m)]
    check(sum(ms[:m])==vf); check(sum(ms[m:])==vg)
    check(cov==sum(wt[z]*sum(a*b for a,b in zip(diffs(0,x),diffs(1,y))) for z,(x,y) in xy.items()))
    for j in range(m):
        for k in range(m):
            if j!=k:
                check(sum(wt[z]*diffs(0,x)[j]*diffs(1,y)[k] for z,(x,y) in xy.items())==0)
    # The switch exchanges the first endpoint in one block between replicas.
    # P_j is the absolute orbit imbalance, using the actual pair weights.
    gate=Q(1,4)
    cov_hybrid=Q(0); var_f=Q(0); var_g=Q(0)
    var_alt=[Q(0),Q(0)]; e_s2=[Q(0),Q(0)]; e_alt2=[Q(0),Q(0)]; e_delta2=[Q(0),Q(0)]
    bad=Q(0); orbit_upper=Q(0); good_sum=Q(0); bad_sum=Q(0)
    f4=sum(wt[z]*fs[x]**4 for z,(x,y) in xy.items())
    g4=sum(wt[z]*gs[y]**4 for z,(x,y) in xy.items())
    # All pair marginals remain original; hybrid values use the same first prefix.
    for z in states:
        x,y=xy[z]; df=diffs(0,x); dg=diffs(1,y)
        for zz in states:
            xx,yy=xy[zz]; weight=wt[z]*wt[zz]
            af=[]; ag=[]; deltaf=[]; deltag=[]; gates=[]; signed=[]
            for j,p in enumerate(laws):
                af.append(mean(0,x[:j]+(xx[j],))-mean(0,x[:j]))
                ag.append(mean(1,y[:j]+(yy[j],))-mean(1,y[:j]))
                deltaf.append(df[j]-af[-1]); deltag.append(dg[j]-ag[-1])
                orig=p[z[j]]*p[zz[j]]
                sw=p[2*xx[j]+y[j]]*p[2*x[j]+yy[j]]
                signed.append((orig-sw)/(orig+sw)); gates.append(abs(signed[-1]))
            a=sum(d*d for d in deltaf); b=sum(d*d for d in deltag)
            cov_hybrid+=weight*sum(f*g for f,g in zip(deltaf,deltag))/2
            var_f+=weight*a; var_g+=weight*b
            for side, ds, alts, D in [(0,df,af,a),(1,dg,ag,b)]:
                e_s2[side]+=weight*sum(d*d for d in ds)**2
                e_alt2[side]+=weight*sum(d*d for d in alts)**2
                e_delta2[side]+=weight*D**2
                var_alt[side]+=weight*sum(d*d for d in alts)
            pprod=sum(abs(f*g)*p for f,g,p in zip(deltaf,deltag,gates))/2
            orbit_upper+=weight*pprod
            if max(gates)>gate:
                bad+=weight; bad_sum+=weight*pprod
            else: good_sum+=weight*pprod
    check(cov_hybrid==cov); check(var_f==2*vf); check(var_g==2*vg)
    check(var_alt==[vf,vg]); check(abs(cov)<=orbit_upper)
    check(sqrle(good_sum,gate**2*vf*vg))
    # The L4 square-function constant is intentionally conservative.
    for side, moment in [(0,f4),(1,g4)]:
        check(e_s2[side]<=16**2*moment)
        check(e_alt2[side]<=48**2*moment)
        check(e_delta2[side]<=128**2*moment)
    # Rare-event estimate using exact squaring twice (avoids rational roots).
    check(bad_sum**4 <= 64**4*bad**2*f4*g4)
    # Check the sharp Cauchy form directly on the actual squared budgets.
    check(bad_sum**4 <= bad**2*e_delta2[0]*e_delta2[1]/16)
    # Exact signed orbit identity computed separately on each prefix and block.
    for j,p in enumerate(laws):
        for past in product(range(4),repeat=j):
            u=tuple(s//2 for s in past); v=tuple(s%2 for s in past)
            local=Q(0); after=Q(0)
            for s,t in product(range(4),repeat=2):
                fx=mean(0,u+(s//2,))-mean(0,u+(t//2,))
                gy=mean(1,v+(s%2,))-mean(1,v+(t%2,))
                w=p[s]*p[t]; swapped=p[2*(t//2)+s%2]*p[2*(s//2)+t%2]
                tau=(w-swapped)/(w+swapped)
                local+=w*fx*gy; after+=w*fx*gy*tau
            check(local==after)
    return cov,vf,vg,f4,g4

for m in (1,2,3):
    for _ in range(10 if m<3 else 6):
        a=fixture(m)

# Telescoping of a genuinely interacting Boolean mark under a hybrid prefix,
# with two different external laws. No product of unconditional marks assumed.
for m in range(1,7):
    words=list(product(range(2),repeat=m))
    f={x:Q(rng.randrange(-9,10),rng.randrange(1,5)) for x in words}
    for _ in range(100):
        x=rng.choice(words); y=rng.choice(words)
        terms=[f[x[:j+1]+y[j+1:]]-f[x[:j]+y[j:]] for j in range(m)]
        check(sum(terms)==f[x]-f[y])
        for j in range(m):
            xx=x[:j]+(y[j],)+x[j+1:]; yy=y[:j]+(x[j],)+y[j+1:]
            check(f[xx[:j+1]+yy[j+1:]]-f[xx[:j]+yy[j:]]==-terms[j])

# Exact scalar BC5 original clock, including unequal padding, complex-mark
# squared amplitudes (the weight need not be symmetric), and equal energies.
for _ in range(800):
    u,v=rng.randrange(1,8),rng.randrange(1,8); b=2*rng.randrange(1,5)
    N=2*(u+v+2*b); t=2*v+2*b
    x,y=Q(rng.randrange(1,6),6),Q(rng.randrange(1,6),6)
    C=lambda s: x**(N-s)*y**s
    D=x**(2*u+b)*y**(2*v+b)*(x**b-y**b)**2
    E=x**(2*u)*y**(2*v)*(x**b-y**b)**4
    check(C(t-b)-2*C(t)+C(t+b)==D)
    check(C(t-2*b)-4*C(t-b)+6*C(t)-4*C(t+b)+C(t+2*b)==E)
    check(D>=0 and E>=0)

# Mixed signed Gram: same two-step width, same pads, no term dropped.
for _ in range(600):
    a,b,c,d=(Q(rng.randrange(-10,11),rng.randrange(1,6)) for _ in range(4))
    check((a-b)*(c-d)==a*c-a*d-b*c+b*d)
    check((a-b)**2<=2*(a*a+b*b))
# Local exterior screening: two actual histories with different exterior
# labels, sharing the local observed exterior. All endpoint pairs are drawn
# from their own original laws. The hybrid mark is never a source law.
for m in (1,2,3):
    for _ in range(6):
        qs=pnorm([rng.randrange(1,8) for _ in range(2)])
        laws=[[pnorm([rng.randrange(1,8) for _ in range(4)]) for j in range(m)] for q in range(2)]
        words=list(product(range(2),repeat=m))
        f={x:Q(rng.randrange(-9,10),rng.randrange(1,5)) for x in words}
        states=[(q,z) for q in range(2) for z in product(range(4),repeat=m)]
        wt={(q,z):qs[q]*prod(laws[q][j][z[j]] for j in range(m)) for q,z in states}
        fx=lambda z:f[tuple(x//2 for x in z)]
        mu=[sum(wt[q,z]*fx(z) for qq,z in states if qq==q)/qs[q] for q in range(2)]
        center=sum(qs[q]*mu[q] for q in range(2))
        sign=[int(mu[q]>center)-int(mu[q]<center) for q in range(2)]
        discrepancy=sum(qs[q]*abs(mu[q]-center) for q in range(2))
        direct=Q(0); hybrid=Q(0); orbit=Q(0); psi=[Q(0)]*m
        for q,z in states:
            x=tuple(s//2 for s in z)
            for p,zz in states:
                y=tuple(s//2 for s in zz); w=wt[q,z]*wt[p,zz]
                diff=sign[q]-sign[p]
                direct+=w*(f[x]-f[y])*diff/2
                for j in range(m):
                    delta=f[x[:j+1]+y[j+1:]]-f[x[:j]+y[j:]]
                    old=laws[q][j][z[j]]*laws[p][j][zz[j]]
                    new=laws[q][j][2*y[j]+z[j]%2]*laws[p][j][2*x[j]+zz[j]%2]
                    tau=(old-new)/(old+new)
                    hybrid+=w*delta*diff*tau/2
                    orbit+=w*abs(delta*diff*tau)/2
                    psi[j]+=w*abs(tau)
        check(discrepancy==direct==hybrid)
        check(discrepancy<=orbit<=2*max(abs(x) for x in f.values())*sum(psi))

# Same-width signed virial Gram on an actual finite transfer. No independent
# normalization for velocity, acceleration, row, or remainder.
import sympy as sp
for _ in range(24):
    K=sp.Matrix([[rng.randrange(1,4) for j in range(3)] for i in range(3)])
    K=K+K.T+12*sp.eye(3)
    h=sp.diag(*(rng.randrange(-3,4) for i in range(3)))
    row=sp.Matrix(3,3,lambda i,j:K[i,j]*rng.randrange(-4,5))
    Bv=(h*K**2-K**2*h)/2
    Ba=h*K**2+K**2*h-2*K*h*K
    Bm=K*row; Bf=Ba-Bm
    l,r=rng.randrange(1,5),rng.randrange(1,5)
    Z=sp.trace(K**(2*(l+r+2)))
    B=[Bv,Ba,Bm,Bf]; P=[K**l*b*K**r for b in B]
    G=sp.Matrix(4,4,lambda i,j:sp.trace(P[i].T*P[j])/Z)
    for i,j in product(range(4),repeat=2):
        check(G[i,j]==sp.trace(B[i].T*K**(2*l)*B[j]*K**(2*r))/Z)
    check(G[1,1]==G[2,2]+G[3,3]+2*G[2,3])
    check(G[0,1]==G[0,2]+G[0,3])
    check(G*sp.Matrix([0,1,-1,-1])==sp.zeros(4,1))

print(f'{checks} exact rational assertions PASS')
