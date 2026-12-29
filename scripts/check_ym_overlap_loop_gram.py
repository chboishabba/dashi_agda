from fractions import Fraction as F
from itertools import product
import hashlib

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

def tr(a): return list(map(list, zip(*a)))
def mm(a,b): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def diag(a): return [[x if i==j else F(0) for j in range(len(a))] for i,x in enumerate(a)]
def add(a,b): return [[x+y for x,y in zip(row,s)] for row,s in zip(a,b)]
def sub(a,b): return [[x-y for x,y in zip(row,s)] for row,s in zip(a,b)]
def scale(a,c): return [[c*x for x in row] for row in a]
def div(a,b): return [[x/y for x,y in zip(row,s)] for row,s in zip(a,b)]
def dot(a,b,w): return sum(x*y*z for rr,ss,tt in zip(a,b,w) for x,y,z in zip(rr,ss,tt))
def mean(a,w): return dot(a, [[F(1)]*len(a) for _ in a], w)
def pair(a): return [[-x-y for y in a] for x in a]
def gram(v,w): return [[dot(a,b,w) for b in v] for a in v]

def fixture(O,lam,b,u,v,h,j):
    n=len(lam); a=u+b//2; c=v+b//2; m=a+c; L=m+b
    p=lambda t:mm(mm(O,diag([x**t for x in lam])),tr(O))
    Kb, Km, KL, Kp = [p(t) for t in (b,m,L,L+b)]
    Z=sum(x**(2*L) for x in lam)
    w=[[x*y/Z for x,y in zip(rr,ss)] for rr,ss in zip(Km,Kp)]
    wl=[[x*x/Z for x in rr] for rr in KL]
    check(sum(map(sum,w))==sum(map(sum,wl))==1)
    H=diag(h); J=diag(j)
    X=mm(mm(p(a),sub(mm(H,Kb),mm(Kb,H))),p(c))
    R=sub(add(mm(p(2*b),H),mm(H,p(2*b))),scale(mm(mm(Kb,H),Kb),2))
    Y=mm(mm(p(u),R),p(v))
    shift=sub(mm(Kb,X),mm(X,Kb))
    check(shift==scale(mm(mm(p(b//2),Y),p(b//2)),-1))
    r=div(shift,Kp); f=div(X,KL)
    E=sum(y*y for rr in Y for y in rr)/Z; D=dot(f,f,wl)
    check(mean(r,w)==0)
    check(dot(r,r,w)<=E)
    def center(g): return add(g,[[ -mean(g,w)]*n for _ in g])
    g=center(pair(h)); k=center(pair(j))
    def ext(g):
        z=[[x*y for x,y in zip(rr,ss)] for rr,ss in zip(Km,g)]
        return div(add(mm(Kb,z),mm(z,Kb)),KL)
    hs=mm(mm(tr(O),H),O); js=mm(mm(tr(O),J),O)
    def mixed(A,B):
        return sum(lam[i]**a*lam[l]**c*(lam[i]**m+lam[l]**m)*(lam[i]**b-lam[l]**b)**2*A[i][l]*B[i][l]/Z for i,l in product(range(n),repeat=2))
    check(dot(r,g,w)==mixed(hs,hs))
    check(dot(r,k,w)==mixed(hs,js))
    check(mixed(hs,js)==mixed(js,hs))
    check(mixed(hs,hs)>=(2 if u==v else 1)*D)
    if u==v:
        check(r==tr(r))
    else:
        X2=mm(mm(p(c),sub(mm(H,Kb),mm(Kb,H))),p(a))
        check(tr(X)==scale(X2,-1))
    M=[dot(r,g,w),dot(r,k,w)]
    G=gram([g,k],w); C=gram([ext(g),ext(k)],wl)
    for v0,v1 in [(1,0),(0,1),(1,1),(1,-2)]:
        gg=add(scale(g,v0),scale(k,v1)); ss=ext(gg)
        pp=dot(r,gg,w); gg2=dot(gg,gg,w); ss2=dot(ss,ss,wl)
        check(pp*pp<=E*gg2)
        check(ss2<=4*gg2)
        check(4*pp*pp<=E*ss2)
    for Mx,fac in [(G,F(1)),(C,F(4))]:
        aa,bb=Mx[0]; _,dd=Mx[1]; det=aa*dd-bb*bb
        check(det>=0)
        if det>0:
            opt=(dd*M[0]**2-2*bb*M[0]*M[1]+aa*M[1]**2)/det
            check(fac*opt<=E)
        else:
            check(aa*M[1]==bb*M[0] if aa else M[0]==0)
    if D:
        check(E*G[0][0]>=(4 if u==v else 1)*D*D)

O4=[[F(x,2) for x in row] for row in [(1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1)]]
# Rational symmetric orthogonal Householder matrices with positive leading eigenvector.
O2=[[F(3,5),F(4,5)],[F(4,5),F(-3,5)]]
for O,sets in [(O4,[(F(1),F(1,2),F(1,3),F(1,4)),(F(1),F(1,3),F(1,3),F(1,5))]),(O2,[(F(1),F(1,2)),(F(1),F(99,100)),(F(1),F(999,1000))])]:
    n=len(O)
    for lam,b,u,v,k in product(sets,[2,4],range(3),range(3),range(2)):
        h=[F((-1)**i) if k else F(i) for i in range(n)]
        j=[F(i*i-i+1) for i in range(n)] if k else h[:]
        fixture(O,lam,b,u,v,h,j)
# Slow two-state exact one-pin variance cost: all expressions retain the actual period.
for n in (8,16,32,64,128,256):
    y=F(n-1,n)**2
    # equal pads: ratio t=y, E/D=(1-y)^2/y, one-pin static norm cannot give a uniform margin.
    check((1-y)**2/y<F(16,n*n))
print(f'{checks} exact rational assertions PASS')
