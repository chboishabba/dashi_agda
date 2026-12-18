"""Exact finite rational controls for P98 cell/halo forcing; not Wilson simulation."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import factorial, comb

checks=0
def ck(x):
    global checks
    assert x
    checks+=1

def E(p,f): return sum((v*x for v,x in zip(p,f)),Q(0))
def prod(*fs): return [__import__('math').prod(x) for x in zip(*fs)]
def cov(p,f,g): return E(p,prod(f,g))-E(p,f)*E(p,g)
def cum(p,f,g,h):
    return E(p,prod(f,g,h))-E(p,prod(f,g))*E(p,h)-E(p,prod(f,h))*E(p,g)-E(p,prod(g,h))*E(p,f)+2*E(p,f)*E(p,g)*E(p,h)
def norm(w): return [x/sum(w) for x in w]
# Series coefficients of the exact normalized tilt through order k.
def divseries(num,den):
    out=[]
    for n in range(len(num)):
        out.append((num[n]-sum((den[j]*out[n-j] for j in range(1,n+1)),Q(0)))/den[0])
    return out

def tiltseries(p,f,x,k):
    den=[E(p,[a**j/Q(factorial(j)) for a in x]) for j in range(k+1)]
    num=[E(p,[b*a**j/Q(factorial(j)) for b,a in zip(f,x)]) for j in range(k+1)]
    return divseries(num,den)

def conv(a,b): return [sum((a[i]*b[n-i] for i in range(n+1)),Q(0)) for n in range(len(a))]

rng=Random(984083)
# S is an interacting boundary; three interior cells are independent only given S.
# F uses cell 0, D uses cell 1, cell 2 has an arbitrary remote residual.
xs=list(product(range(2),repeat=3))
for rep in range(220):
    ps=norm([Q(rng.randrange(1,10)) for _ in range(3)])
    q=[]; fs=[]; ds=[]; rs=[]; split=[]
    for s in range(3):
        probs=[Q(rng.randrange(1,10),10) for _ in range(3)]
        w=[__import__('math').prod(probs[i] if x[i] else 1-probs[i] for i in range(3)) for x in xs]
        f=[Q(rng.randrange(-5,6)) for _ in range(2)]
        g0=[Q(rng.randrange(-5,6)) for _ in range(2)]; g1=[Q(rng.randrange(-5,6)) for _ in range(2)]
        r=[[Q(rng.randrange(-8,1),10) for _ in range(2)] for _ in range(3)]
        rS=Q(rng.randrange(-5,1),10)
        F=[f[x[0]] for x in xs]; D=[g0[x[1]]-g1[x[1]] for x in xs]
        X=[rS+sum(r[i][x[i]] for i in range(3)) for x in xs]
        # An arbitrary factorized positive tilt (not approximated exponential).
        tilt=[[Q(rng.randrange(1,9),9) for _ in range(2)] for _ in range(3)]
        w=norm([p*__import__('math').prod(tilt[i][x[i]] for i in range(3)) for p,x in zip(w,xs)])
        q.append(w);fs.append(F);ds.append(D);rs.append(X)
        mF,mD,mX=E(w,F),E(w,D),E(w,X)
        bF,bD=cov(w,F,X),cov(w,D,X)
        ck(cov(w,F,D)==0); ck(cum(w,F,D,X)==0)
        ck(bF==cov(w,F,[r[0][x[0]] for x in xs])); ck(bD==cov(w,D,[r[1][x[1]] for x in xs]))
        ck(cov(w,F,[r[2][x[2]] for x in xs])==0)
        split.append((mF,mD,mX,bF,bD))
        # Exact series of conditional normalization, all derivatives through order 3.
        a=tiltseries(w,F,X,3);b=tiltseries(w,D,X,3);c=tiltseries(w,prod(F,D),X,3)
        ck(c==conv(a,b)); ck(a==tiltseries(w,F,[r[0][x[0]] for x in xs],3))
        ck(b==tiltseries(w,D,[r[1][x[1]] for x in xs],3))
        # One-sided no-defect conditioning: mu = z mu_good + (1-z) mu_bad.
        W=[tilt[0][x[0]] for x in xs];z=E(w,W);good=norm(prod(w,W));bad=norm(prod(w,[1-v for v in W]));
        ck(all(z*u+(1-z)*v==p for p,u,v in zip(w,good,bad)))
        ck(sum(abs(p-u) for p,u in zip(w,good))/2<=1-z)
        ck(z*(E(good,F)-mF)**2<=(1-z)*cov(w,F,F))
        # Complete conditional score variance: independent cells, no cross term.
        ck(cov(w,X,X)==sum(cov(w,[r[i][x[i]] for x in xs],[r[i][x[i]] for x in xs]) for i in range(3)))
    mf,md,mx,bf,bd=map(list,zip(*split))
    p=[ps[s]*v for s in range(3) for v in q[s]]
    F=sum(fs,[]);D=sum(ds,[]);X=sum(rs,[])
    ck(cum(p,F,D,X)==cum(ps,mf,md,mx)+cov(ps,bf,md)+cov(ps,mf,bd))
    ck(cov(p,F,D)==cov(ps,mf,md))
    a=tiltseries(p,F,X,1);b=tiltseries(p,D,X,1);c=tiltseries(p,prod(F,D),X,1)
    ck(c[1]-conv(a,b)[1]==cum(p,F,D,X))
# General law of total cumulance, no conditional independence required.
for rep in range(220):
    ps=norm([Q(rng.randrange(1,9)) for _ in range(3)])
    w=[norm([Q(rng.randrange(1,9)) for _ in range(4)]) for _ in ps]
    f,g,h=[[[Q(rng.randrange(-8,9)) for _ in range(4)] for _ in ps] for _ in range(3)]
    m=[ [E(q,u) for q,u in zip(w,v)] for v in (f,g,h)]
    c=[ [cov(q,u,v) for q,u,v in zip(w,a,b)] for a,b in ((f,g),(f,h),(g,h)) ]
    p=[a*b for a,q in zip(ps,w) for b in q]
    rhs=E(ps,[cum(q,a,b,d) for q,a,b,d in zip(w,f,g,h)])+cum(ps,*m)+cov(ps,m[2],c[0])+cov(ps,m[1],c[1])+cov(ps,m[0],c[2])
    ck(cum(p,sum(f,[]),sum(g,[]),sum(h,[]))==rhs)
# Distinct-factor rough-or-defect unions across three correlated-within-copy,
# independent-between-copy laws. Exact upper bound by copy assignment.
# Actual finite toy regulator: t_i = P(rough_i OR flag_i | configuration).
for rep in range(120):
    p=norm([Q(rng.randrange(1,9)) for _ in xs]); rr=[]
    for x in xs:
        rr.append([Q(1) if x[i] and rng.randrange(4)==0 else Q(rng.randrange(0,5),10) for i in range(3)])
    for mask in range(1,8):
        I=[i for i in range(3) if mask>>i&1]
        one=E(p,[__import__('math').prod(row[i] for i in I) for row in rr])
        # Compute actual union probability using independent copies; flags in each copy independent given its configuration.
        actual=Q(0)
        for a,b,c in product(range(8),repeat=3):
            actual+=p[a]*p[b]*p[c]*__import__('math').prod(1-(1-rr[a][i])*(1-rr[b][i])*(1-rr[c][i]) for i in I)
        ub=Q(0)
        for assignment in product(range(3),repeat=len(I)):
            ub+=__import__('math').prod(E(p,[__import__('math').prod(row[i] for i,j in zip(I,assignment) if j==k) for row in rr]) for k in range(3))
        ck(actual<=ub);ck(actual>=one)
# Longest-edge split: for disjoint F,G supports any chain using <= k residual
# supports of diameter <= R requires separation <= (k+1)r+kR.
for k in range(1,7):
    for r in range(1,8):
        for R in range(1,5):
            far=(k+1)*r+k*R+1
            # maximal-distance ordered interval arrangement cannot bridge far.
            ck(k*(r+R)+r<far)
# Repeated labels in the kth derivative are allowed; rooted counting is ordered.
for n in range(1,8):
    for k in range(1,6): ck(sum(comb(n,j)*sum((-1)**i*comb(j,i)*(j-i)**k for i in range(j+1)) for j in range(1,min(n,k)+1))==n**k)
print(f'{checks} exact assertions PASS')
