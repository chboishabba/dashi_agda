"""TG87: exact finite shared-half score controls, not a continuum YM test."""
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random
import sympy as S
import numpy as np
from scipy.special import roots_jacobi, ive

n = 0
def ck(v):
    global n
    assert bool(v)
    n += 1

# Literal component incidences and geodesic second-derivative envelope.
star = [(i,j) for i,j in combinations(range(8),2) if i//2 != j//2]
ck(len(star)==24)
ck(all(sum(i in e for e in star)==6 for i in range(8)))
ck(len([(0,1)]*6)==6)
for k in product(range(3),repeat=8):
    ck(sum((k[i]+k[j])**2 for i,j in star)<=12*sum(t*t for t in k))
# Moment envelope from P(X>L+t)<=exp(-t): integrate the tail symbolically.
t,L=S.symbols('t L', nonnegative=True)
ck(S.integrate(2*(L+t)*S.exp(-t),(t,0,S.oo))+L**2==L**2+2*L+2)
ck(S.expand((L+2)**2-(L**2+2*L+2))==2*L+2)

# Exact Gamma(3/2,1) moments and monotone reweighting comparison.
ck(S.gamma(S.Rational(5,2))/S.gamma(S.Rational(3,2))==S.Rational(3,2))
ck(S.gamma(S.Rational(7,2))/S.gamma(S.Rational(3,2))==S.Rational(15,4))
for weights in product(range(1,4),repeat=4):
    for g in ((4,3,2,1),(1,1,0,0),(3,3,3,3)):
        for k in (1,2,3):
            ck(sum(w*g[i]*i**k for i,w in enumerate(weights))*sum(weights)<=sum(w*g[i] for i,w in enumerate(weights))*sum(w*i**k for i,w in enumerate(weights)))

rng=Random(369)
for rep in range(64):
    # Boundary x; retained e; three private, conditionally independent components.
    # Scores and mark tangents are instantaneous exact derivatives under w'=-S*w.
    xs=range(3); es=range(2); us=list(product(range(2),repeat=3))
    w={}; score={}; dots={}; F={}; Epart={}
    for x,e in product(xs,es):
        weights=[[Q(rng.randint(1,5)) for _ in range(2)] for _ in range(3)]
        a=[[Q(rng.randint(-4,6)) for _ in range(2)] for _ in range(3)]
        outer=Q(rng.randint(1,7)); B=Q(rng.randint(-5,8))
        for u in us:
            k=(x,e,u); w[k]=outer
            for j in range(3): w[k]*=weights[j][u[j]]
            Epart[k]=[a[j][u[j]] for j in range(3)]
            score[k]=B+sum(Epart[k])
            # Different supports: component 2 is invisible to both marks.
            F[k]=[Q((x+1)*(1+u[0])-(e+2)*u[1]),Q((e+1)*(2*u[0]-1)+x*u[1])]
            dots[k]=[Q(u[0]-x,3),Q(u[1]+e,5)]
    mass={x:sum(w[k] for k in w if k[0]==x) for x in xs}
    Z=sum(t*t for t in mass.values()); pi={x:mass[x]**2/Z for x in xs}
    p=lambda x,k:w[k]/mass[x]
    def mean(x,fn):return sum(p(x,k)*fn(k) for k in w if k[0]==x)
    sx={x:mean(x,lambda k:score[k]) for x in xs}
    S0=sum(pi[x]*sx[x] for x in xs)
    f=[[mean(x,lambda k:F[k][i]) for x in xs] for i in range(2)]
    norm=[sum(pi[x]*f[i][x]**2 for x in xs) for i in range(2)]
    T=sum(norm); r=norm[0]/T
    ck(T>0 and 0<=r<=1)
    gp=[[Q(0) for x in xs] for i in range(2)]
    gr=[[Q(0) for x in xs] for i in range(2)]
    gd=[[mean(x,lambda k:dots[k][i]) for x in xs] for i in range(2)]
    for x,e in product(xs,es):
        ks=[(x,e,u) for u in us]; W=sum(w[k] for k in ks); pE=W/mass[x]
        def E(fn):return sum(w[k]*fn(k) for k in ks)/W
        se=E(lambda k:score[k])
        for i in range(2):
            m=E(lambda k:F[k][i]); direct=E(lambda k:(F[k][i]-m)*(score[k]-se))
            pieces=[]; norms=[]; sv=[]
            for j in range(3):
                ma={v:sum(w[k] for k in ks if k[2][j]==v) for v in (0,1)}
                d={v:sum(w[k]*F[k][i] for k in ks if k[2][j]==v)/ma[v]-m for v in (0,1)}
                aj=E(lambda k:Epart[k][j])
                pieces.append(E(lambda k:d[k[2][j]]*(Epart[k][j]-aj)))
                norms.append(E(lambda k:d[k[2][j]]**2))
                sv.append(E(lambda k:(Epart[k][j]-aj)**2))
            ck(pieces[2]==0 and norms[2]==0)
            ck(sum(pieces)==direct)
            ck(sum(norms)<=E(lambda k:(F[k][i]-m)**2))
            ck(direct**2<=sum(norms)*sum(sv[:2]))
            gp[i][x]+=pE*direct
            gr[i][x]+=pE*(m-f[i][x])*(se-sx[x])
    for i,x in product(range(2),xs):
        ck(gp[i][x]+gr[i][x]==mean(x,lambda k:(F[k][i]-f[i][x])*(score[k]-sx[x])))
    # Differentiate unnormalized squared half amplitudes and the actual trace.
    Zdot=-2*sum(mass[x]**2*sx[x] for x in xs)
    nd=[]
    for i in range(2):
        P={x:mass[x]*f[i][x] for x in xs}
        Pd={x:sum(w[k]*(dots[k][i]-score[k]*F[k][i]) for k in w if k[0]==x) for x in xs}
        d=2*sum(P[x]*Pd[x] for x in xs)/Z-norm[i]*Zdot/Z
        nd.append(d)
        ck(d==2*sum(pi[x]*(f[i][x]*(gd[i][x]-gp[i][x]-gr[i][x])-f[i][x]**2*(sx[x]-S0)) for x in xs))
    rd=(nd[0]-r*sum(nd))/T
    xi={x:pi[x]*(f[0][x]**2+f[1][x]**2)/T for x in xs}
    kappa={x:f[0][x]**2/(f[0][x]**2+f[1][x]**2) if xi[x] else Q(0) for x in xs}
    ck(sum(xi.values())==1 and sum(xi[x]*kappa[x] for x in xs)==r)
    end=-2*sum(xi[x]*(kappa[x]-r)*sx[x] for x in xs)
    def part(g):return 2*sum(pi[x]*((1-r)*f[0][x]*g[0][x]-r*f[1][x]*g[1][x]) for x in xs)/T
    ck(rd==end+part(gd)-part(gp)-part(gr))
    for g in (gp,gr,gd):
        ck(part(g)**2<=4*r*(1-r)*sum(pi[x]*g[i][x]**2 for i,x in product(range(2),xs))/T)
    # Common boundary score shifts by a scalar cancel exactly, with no D inverse.
    ck(end==-2*sum(xi[x]*(kappa[x]-r)*(sx[x]+137) for x in xs))
    mean_s=sum(xi[x]*sx[x] for x in xs)
    ck(end**2<=4*r*(1-r)*sum(xi[x]*(sx[x]-mean_s)**2 for x in xs))
print(f'{n} exact checks PASS')
# Continuous SU(2) singleton diagnostics, not certified numerical enclosures.
t,w=roots_jacobi(512,.5,.5); numeric=0
for R in (0.01,.1,1,2,4,8,16,32,64,128,256,512,1024):
    p=w*np.exp(R*(t-1));p/=p.sum();X=R*(1-t)
    assert np.dot(p,X)<=1.5+1e-8 and np.dot(p,X*X)<=3.75+1e-8
    numeric+=2
# Two original frozen contexts: same mean, different logarithmic slopes.
for b in (16,32,64,128,256,512,1024,2048,4096):
    m=lambda z:ive(2,z)/ive(1,z)
    dm=lambda z:1-3*m(z)/z-m(z)**2
    c=m(b)/m(2*b)
    left=b*dm(b);right=2*b*c*dm(2*b)
    assert 0<c<1 and abs(c*m(2*b)-m(b))<1e-12
    assert left>right and abs(b*(left-right)-.75)<.12
    numeric+=2
print(f'{numeric} numerical singleton controls PASS')
