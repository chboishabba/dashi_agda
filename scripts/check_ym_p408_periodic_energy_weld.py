"""Finite exact controls for the periodic/absolute-energy weld, not Wilson integration."""
from itertools import combinations, product
import sympy as s

R = s.Rational
I = s.eye(4)
W = s.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
P0 = W*s.diag(1,R(1,2),R(1,3),R(1,6))*W.T
checks = 0

def ck(x):
    global checks
    assert x
    checks += 1

def projection(parts):
    return s.Matrix(4,4,lambda i,j: next((R(1,len(p)) for p in parts if i in p and j in p),0))

K0 = (projection(((0,),(1,2,3)))+projection(((0,1),(2,3)))+projection(((0,2),(1,3))))/3

def psd(A):
    ck(A==A.T)
    for k in range(1,A.rows+1):
        for ix in combinations(range(A.rows),k):
            ck(A.extract(ix,ix).det()>=0)

def sqroot_bound(value, base, cross):
    # value <= base+sqrt(cross), with rational data.
    ck(cross>=0 and (value<=base or (value-base)**2<=cross))

for t in (R(1),R(1,4),R(1,32)):
    P=I-t*(I-P0); K=I-t*(I-K0)
    lam=list((W.T*P*W).diagonal())
    ck(P*K!=K*P)
    psd(P); psd(K); psd(2*(I-P)-(I-K))
    for j in (1,2,4):
        Kj=K**j; psd(2*j*(I-P)-(I-Kj))
        for f in (s.Matrix([1,-2,3,-4]),s.Matrix([1,0,0,-1]),s.Matrix([2,2,-1,3])):
            b=max(map(abs,f)); A=W.T*s.diag(*f)*W; B=W.T*s.diag(*(Kj*f))*W
            for m in (2,3,4):
                ix=list(range(m)); X=(A-B).extract(ix,ix)
                delta2=16*j*(1-lam[m-1])*b*b
                psd(delta2*s.eye(m)-X.T*X)
                # Two-sided exceptional multiplication comparison.
                for event in ((0,),(1,3)):
                    C=(W.T*s.diag(*(int(u in event) for u in range(4)))*W).extract(ix,ix)
                    F=(W.T*s.diag(*(f[u]*int(u in event) for u in range(4)))*W).extract(ix,ix)
                    psd(b*C-F); psd(b*C+F)
                for M in (8,12):
                    Z=sum(x**M for x in lam)
                    for r in (1,3,M-1):
                        def C(Cmat):
                            return sum(Cmat[u,v]**2*lam[u]**r*lam[v]**(M-r) for u,v in product(ix,repeat=2))/Z
                        ck(0<=C(A)<=b*b and 0<=C(B)<=b*b)
                        ck((C(A)-C(B))**2<=4*b*b*delta2)
    # Original positive periodic pair and two-endpoint conditional law.
    for M in (5,8,12):
        Z=s.trace(P**M); pi=[(P**M)[u,u]/Z for u in range(4)]
        for b in (1,2):
            Pb=P**b; P2b=P**(2*b); close=P**(M-2*b)
            for f in (s.Matrix([1,-2,3,-4]),s.Matrix([1,0,0,-1])):
                n=sum(pi[u]*f[u]**2 for u in range(4))
                C=sum(f[u]*f[v]*Pb[u,v]*(P**(M-b))[v,u] for u,v in product(range(4),repeat=2))/Z
                D=n-C
                e=0
                for u,v in product(range(4),repeat=2):
                    probs=[Pb[u,w]*Pb[w,v]/P2b[u,v] for w in range(4)]
                    e+=P2b[u,v]*close[v,u]/Z*(sum(probs[w]*f[w]**2 for w in range(4))-sum(probs[w]*f[w] for w in range(4))**2)
                ck(0<=e<=2*D)
                for event in ((0,),(1,3)):
                    p=max(sum(Pb[u,w]*Pb[w,v] for w in event)/P2b[u,v] for u,v in product(range(4),repeat=2))
                    weighted=sum(pi[w]*f[w]**2 for w in event)
                    sqroot_bound(weighted,p*n+2*D,8*p*n*D)
                    ck(weighted<=2*p*n+4*D)
            for x,y in combinations(lam,2):
                z=min(x,y)/max(x,y)
                r=(z**b+z**(M-b))/(1+z**M)
                ck(0<=1-r<=1-z**b<=b*(1-z))

# Same normalized positive periodic marked trace; no state-count factor
# in the slice-mark bounded-operator comparison.
lam=[R(1),R(3,4),R(1,2),R(1,4)]
H=s.Matrix([[1,2,0,-1],[-2,0,3,1],[1,4,-2,2],[0,1,-1,3]])
for width,k,M0,M in product((0,1),(1,2),(14,16),(30,40)):
    r0=3; r=8
    Z=lambda m: sum(x**m for x in lam)
    def D(m,r,ix):
        return sum(H[u,v]**2*lam[u]**r*lam[v]**(m-2*width-r)*(1-(lam[u]/lam[v])**k)**2 for u,v in ix)/Z(m)
    def Q(m,r,ix,q):
        return (1+q*q)*D(m,r,ix)-q*(D(m,r-k,ix)+D(m,r+k,ix))
    allpairs=list(product(range(4),repeat=2))
    for alpha,root in product((R(3,4),R(1,2)),(R(1,2),R(3,4))):
        q=root**k
        hi=[(u,v) for u,v in allpairs if max(lam[u],lam[v])<=alpha]
        low=[(u,v) for u,v in allpairs if min(lam[u],lam[v])>=alpha*root]
        outside=[p for p in allpairs if p not in low]
        tail=alpha**(M-M0)*Z(M0)/Z(M)*D(M0,r0,allpairs)
        ck(0<=D(M,r,hi)<=tail)
        ck(Q(M,r,hi,q)<=(1-q)**2*D(M,r,hi))
        ck(Q(M,r,outside,q)<=(1-q)**2*D(M,r,hi))
        ck(Q(M,r,allpairs,q)<=Q(M,r,low,q)+(1-q)**2*tail)
# Integrated original-form signed upper envelope on a finite comparator.
for t,j,alpha,root in product((R(1),R(1,4)),(1,3),(R(1,2),R(3,4)),(R(1,2),R(3,4))):
    P=I-t*(I-P0); K=I-t*(I-K0); lam=list((W.T*P*W).diagonal())
    f=s.Matrix([1,-2,3,-4]); b=max(map(abs,f)); M,M0,r,r0,k=30,14,8,3,1
    q=root; Z=lambda m:sum(x**m for x in lam)
    A=W.T*s.diag(*f)*W; event=(0,)
    freg=s.Matrix([0 if u in event else f[u] for u in range(4)])
    B=W.T*s.diag(*(K**j*freg))*W
    ix=[u for u in range(4) if lam[u]>=alpha*root]
    low=list(product(ix,repeat=2)); allpairs=list(product(range(4),repeat=2))
    def D(mat,m,r,pairs):
        return sum(mat[u,v]**2*lam[u]**r*lam[v]**(m-r)*(1-lam[u]/lam[v])**2 for u,v in pairs)/Z(m)
    def Q(mat,m,r,pairs):
        return (1+q*q)*D(mat,m,r,pairs)-q*(D(mat,m,r-1,pairs)+D(mat,m,r+1,pairs))
    C=(W.T*s.diag(*(int(u in event) for u in range(4)))*W).extract(ix,ix)
    d=min(1,s.trace(C)); psd(d*s.eye(len(ix))-C)
    tail=(1-q)**2*alpha**(M-M0)*Z(M0)/Z(M)*D(A,M0,r0,allpairs)
    rough=8*(1+q)**2*b*b*d
    pred2=(32*(1+q)**2*b*b)**2*j*(1-alpha*root)
    sqroot_bound(Q(A,M,r,allpairs),Q(B,M,r,low)+rough+tail,pred2)
print(f'PASS {checks} exact assertions')
