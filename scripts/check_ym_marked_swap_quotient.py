"""Exact finite TG149 controls; no continuous Wilson integration."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1


def mul(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(len(a))) for j in range(len(a))) for i in range(len(a)))


def power(a,k):
    out=tuple(tuple(F(i==j) for j in range(len(a))) for i in range(len(a)))
    for _ in range(k): out=mul(out,a)
    return out


def joint(K,l,r):
    n=len(K); L=l+r+2
    a,b,c,d=(power(K,k) for k in (l,r,2,L))
    Z=sum(power(K,2*L)[i][i] for i in range(n))
    P={(x,y,p,q):a[p][x]*c[x][y]*b[y][q]*d[q][p]/Z for x,y,p,q in product(range(n),repeat=4)}
    check(sum(P.values())==1)
    return P


def quotient(P,feature):
    Q=defaultdict(F)
    for (x,y,p,q),w in P.items(): Q[feature[x],feature[y],p,q]+=w
    return Q


def calc(P,h):
    B=F(0); raw=F(0); pin=defaultdict(F); V=defaultdict(F); M={}; score={}
    for k,u in P.items():
        x,y,p,q=k; w=P[y,x,p,q]; m=(u+w)/2; t=(u-w)/(u+w); v=(h[x]-h[y])/2
        M[k]=m; score[k]=t; B+=m*v*v*t*t; raw+=m*v*v
        pin[p,q]+=m; V[p,q]+=m*v*t
    V={k:w/pin[k] for k,w in V.items()}
    D=sum(pin[k]*V[k]**2 for k in pin)
    residual=sum(m*((h[x]-h[y])/2*score[x,y,p,q]-V[p,q])**2 for (x,y,p,q),m in M.items())
    check(B==D+residual)
    check(D<=B<=raw)
    return B,D,raw,M,score


def tensor(a,b):
    n,m=len(a),len(b)
    return tuple(tuple(a[i//m][j//m]*b[i%m][j%m] for j in range(n*m)) for i in range(n*m))

for K in (((F(5),F(1),F(2)),(F(1),F(4),F(1)),(F(2),F(1),F(5))),((F(3),F(1),F(1)),(F(1),F(3),F(1)),(F(1),F(1),F(3)))):
    for l,r in product(range(1,4),repeat=2):
        P=joint(K,l,r)
        for feature in ((0,0,1),(0,1,0),(0,1,2),(0,0,0)):
            for h in ({i:F(i) for i in set(feature)},{i:F(i*i-1) for i in set(feature)}):
                B,D,raw,M,t=calc(P,dict(enumerate(h[i] for i in feature)))
                Q=quotient(P,feature); C,Dq,rawq,_,s=calc(Q,h)
                check(D==Dq and raw==rawq)
                loss=sum(m*((h[feature[x]]-h[feature[y]])/2)**2*(t[x,y,p,q]-s[feature[x],feature[y],p,q])**2 for (x,y,p,q),m in M.items())
                check(B-C==loss)
                check(D<=C<=B)

# Active mark with an independent spectator: coarse score cancels exactly,
# while full score includes unrelated orientation information.
K=((F(3),F(1)),(F(1),F(2)))
S=((F(2),F(1)),(F(1),F(2)))
for l,r in product(range(1,4),repeat=2):
    P=joint(K,l,r); h={0:F(-1),1:F(1)}
    B,D,raw,_,_=calc(P,h)
    T=joint(tensor(K,S),l,r); feature=(0,0,1,1)
    C,Dc,rawc,_,_=calc(quotient(T,feature),h)
    full,Df,rawf,_,_=calc(T,dict(enumerate(h[i] for i in feature)))
    check(C==B and Dc==D==Df and raw==rawc==rawf)
    check(full>=C)
    check(full>C)

# Exact squared Hellinger product bound, equal pads on symmetric binary K.
# For off-diagonal endpoints the geometric mean of the pin products is
# independent of p,q; same-endpoint affinity is one.
K=((F(2),F(1)),(F(1),F(2)))
for l in range(1,7):
    P=joint(K,l,l); L=2*l+2; a=power(K,l); c=power(K,L); R=power(K,2*L-2)
    H=a[0][0]*a[0][1]*sum(sum(row) for row in c)/R[0][1]
    check(0<H<1)
    prob=sum(w for (x,y,p,q),w in P.items() if x!=y)
    eta=1-prob+prob*H*H
    check(0<eta<1)
    # H-bound with N spectators increases to raw variance. Active mark
    # is the same binary model, so its raw velocity square is prob.
    old=prob*(1-H*H)
    for N in range(1,13):
        new=prob*(1-H*H*eta**N)
        check(old<new<prob)
        old=new
print(f'{checks} exact rational assertions PASS')
