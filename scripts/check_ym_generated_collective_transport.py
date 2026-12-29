"""TG122: exact conditional contact and periodic temporal averaging controls."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import sympy as S
N=0
def ck(x):
    global N
    assert bool(x)
    N+=1
# Nonproduct finite source: two binary coordinates per slice, positive transfer
# with one temporal factor per coordinate, arbitrary coupled magnetic weight.
# Exact cycle on 4 slices; simultaneous deletion of one bit at slices 0,2.
for seed in range(1,5):
    states=list(product((0,1),repeat=2)); n=4
    mag=[1+((i+1)*seed)%5 for i in range(4)]
    K=[[F(mag[x]*mag[y]*(2 if states[x][0]==states[y][0] else 1)*(3 if states[x][1]==states[y][1] else 1)) for y in range(4)] for x in range(4)]
    hist=list(product(range(4),repeat=n)); weights=[]
    for x in hist:
        w=F(1)
        for t in range(n):w*=K[x[t]][x[(t+1)%n]]
        weights.append(w)
    Z=sum(weights); weights=[w/Z for w in weights]
    # each mark uses first bit at its center, optionally second bit at center
    # and adjacent slices. The deleted link does not occur in the other mark.
    def mark(x,t,k):return F((2*states[x[t]][0]-1)*(1+k*states[x[t]][1])+states[x[(t+1)%n]][1])
    def localmean(x,t,k):
        ys=[]; ws=[]
        for bit in (0,1):
            y=list(x); y[t]=states.index((bit,states[x[t]][1]));ys.append(y)
            ws.append(K[y[(t-1)%n]][y[t]]*K[y[t]][y[(t+1)%n]])
        return sum(w*mark(y,t,k) for w,y in zip(ws,ys))/sum(ws)
    hs=[[mark(x,t,k) for x in hist] for t,k in product((0,2),(0,1,2))]
    gs=[[localmean(x,t,k) for x in hist] for t,k in product((0,2),(0,1,2))]
    def dot(a,b):return sum(w*x*y for w,x,y in zip(weights,a,b))
    def cov(a,b):return dot(a,b)-sum(w*x for w,x in zip(weights,a))*sum(w*y for w,y in zip(weights,b))
    for i,j in product(range(6),repeat=2):
        res=[a-b for a,b in zip(hs[i],gs[i])]
        ck(dot(res,gs[j])==0)
        if i//3!=j//3:ck(cov(hs[i],hs[j])==cov(gs[i],gs[j]));ck(dot(res,[a-b for a,b in zip(hs[j],gs[j])])==0)
    for coeff in [(1,-2,1,3,-1,2),(1,1,1,1,1,1),(-1,0,1,2,-2,0)]:
        h=[sum(c*a[z] for c,a in zip(coeff,hs)) for z in range(len(hist))]
        g=[sum(c*a[z] for c,a in zip(coeff,gs)) for z in range(len(hist))]
        res=[a-b for a,b in zip(h,g)]
        ck(cov(h,h)==cov(g,g)+dot(res,res));ck(cov(g,g)<=cov(h,h))
# spectral average of arbitrary real (not necessarily symmetric) width-2 kernel
for seed in range(1,9):
    W=S.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
    lam=[S.Integer(1),S.Rational(seed+1,3*(seed+2)),S.Rational(1,seed+4),S.Rational(1,seed+5)]
    K=W*S.diag(*lam)*W.T
    Fval={(x,z,y):S.Rational(((x+2*z+seed*y)**2+seed)%13-6,7) for x,z,y in product(range(4),repeat=3)}
    B=S.Matrix(4,4,lambda x,y:sum(K[x,z]*K[z,y]*Fval[x,z,y] for z in range(4)))
    M=W.T*B*W
    for b,i,j,m,s in [(2,1,1,2,2),(2,2,3,3,2),(4,2,3,2,3),(4,4,3,3,3)]:
        T=i+j+b; width=2+(m-1)*s; Z=sum(x**(2*T) for x in lam)
        BA=sum((K**(k*s)*B*K**((m-1-k)*s) for k in range(m)),S.zeros(4))/m
        MA=W.T*BA*W
        for p,q in product(range(4),repeat=2):
            ck(MA[p,q]==M[p,q]*sum(lam[p]**(k*s)*lam[q]**((m-1-k)*s) for k in range(m))/m)
        L=K**(T-width)*BA; R=BA*K**(T-width)
        norm=lambda X:sum(x*x for x in X)/Z
        for v in [S.Rational(1,4),S.Rational(1,2),S.Rational(3,4),S.Integer(1)]:
            g=sum(v**(k*s) for k in range(m))/m
            f=1-v**b; dn=0
            for p,q in product(range(4),repeat=2):
                if min(lam[p],lam[q])>=v*max(lam[p],lam[q]):
                    dn+=lam[p]**(2*(i-1))*lam[q]**(2*(j-1))*(lam[p]**b-lam[q]**b)**2*M[p,q]**2/Z
            ck(g*g*dn<=f*f*(norm(L)+norm(R)))
# Slow retained coherent mode: exact contact is zero but physical ratio vanishes.
for n in (2,4,8,16,32,64):
    y=(1-F(1,n*n))**(2*n);ck((1-y)**2/y<=F(16,n*n))
# Signed window: use a longer displacement d=k*b to cancel static mass.
# Test both transported orientations and the exact common-period Jensen bound.
for seed in range(1,7):
    W=S.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
    lam=[S.Integer(1),S.Rational(seed+2,3*(seed+3)),S.Rational(1,seed+4),S.Rational(1,seed+6)]
    K=W*S.diag(*lam)*W.T
    h=S.diag(1,-2,seed%3,2)
    B=K*h*K; M=W.T*B*W
    for b,i,j,m,k in [(2,2,2,2,1),(2,4,4,3,2),(4,5,6,2,2),(2,2,3,2,2)]:
        s=2; d=k*b; T=i+j+b; width=2+(m-1)*s+d
        if width>T:continue
        Z=sum(z**(2*T) for z in lam)
        BA=sum((K**(l*s)*B*K**((m-1-l)*s) for l in range(m)),S.zeros(4))/m
        BF=BA*K**d-K**d*BA
        L=K**(T-width)*BF; R=BF*K**(T-width)
        norm=lambda X:sum(x*x for x in X)/Z
        weights={}
        for t in range(m):
            weights[t*s]=weights.get(t*s,F(0))+F(1,m)
            weights[t*s+d]=weights.get(t*s+d,F(0))-F(1,m)
        ck(sum(weights.values())==0);ck(sum(w*w for w in weights.values())<=F(2,m))
        C=lambda u:S.trace(h*K**u*h*K**(2*T-u))/Z
        var=sum(w*z*C(abs(t-u)) for t,w in weights.items() for u,z in weights.items())
        ck(var>=0);ck(norm(L)<=var);ck(norm(R)<=var)
        for v in [S.Rational(1,4),S.Rational(1,2),S.Rational(3,4),S.Rational(9,10)]:
            g=sum(v**(t*s) for t in range(m))/m
            g2=sum(v**(t*b) for t in range(k));dn=0
            for p,q in product(range(4),repeat=2):
                if min(lam[p],lam[q])>=v*max(lam[p],lam[q]):
                    dn+=lam[p]**(2*(i-1))*lam[q]**(2*(j-1))*(lam[p]**b-lam[q]**b)**2*M[p,q]**2/Z
            ck((g*g2)**2*dn<=norm(L)+norm(R));ck((g*g2)**2*dn<=2*var)
print(f'{N} exact rational assertions PASS')
b=Path(__file__).read_bytes();print('git blob',hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest())
