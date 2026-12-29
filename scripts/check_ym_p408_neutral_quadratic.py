from fractions import Fraction as F
from itertools import product, permutations
from random import Random

# Degree-four S^2 cubature with rational unit vectors, not a Wilson quadrature.
axes = [tuple(F(s if i == j else 0) for i in range(3)) for j in range(3) for s in (-1,1)]
other = sorted({tuple(F(s*x,3) for s,x in zip(sign,p)) for p in set(permutations((2,2,1))) for sign in product((-1,1),repeat=3)})
ang = [(F(13,40*len(axes)),n) for n in axes] + [(F(27,40*len(other)),n) for n in other]
checks=0
def eq(x,y):
    global checks
    assert x==y,(x,y)
    checks+=1
for i in range(3):
    for j in range(3):
        eq(sum(w*n[i]*n[j] for w,n in ang),F(i==j,3))
        for k in range(3):
            eq(sum(w*n[i]*n[j]*n[k] for w,n in ang),0)
            for l in range(3):
                eq(sum(w*n[i]*n[j]*n[k]*n[l] for w,n in ang),F((i==j and k==l)+(i==k and j==l)+(i==l and j==k),15))
# Several exact radial probability fixtures with rational t and sqrt(1-t^2).
rad0=[(F(0),F(1)),(F(3,5),F(4,5)),(F(-4,5),F(3,5)),(F(1),F(0))]
rng=Random(369)
def matrix():
    a=[[F(rng.randint(-8,8),rng.randint(1,5)) for j in range(4)] for i in range(4)]
    return [[(a[i][j]+a[j][i])/2 for j in range(4)] for i in range(4)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def q(A,u):return sum(A[i][j]*u[i]*u[j] for i in range(4) for j in range(4))
for _ in range(240):
    ws=[rng.randint(1,7) for t,r in rad0]; rad=[(F(w,sum(ws)),t,r) for w,(t,r) in zip(ws,rad0)]
    A,B=matrix(),matrix()
    ca=sum(A[i][i] for i in range(1,4))/3; cb=sum(B[i][i] for i in range(1,4))/3
    bdot=dot(A[0][1:],B[0][1:]); tr0=sum((A[i][j]-(ca if i==j else 0))*(B[i][j]-(cb if i==j else 0)) for i in range(1,4) for j in range(1,4))
    ea=eb=eab=F(0)
    for wr,t,r in rad:
        ma=mb=mab=F(0)
        for wa,n in ang:
            u=(t,)+tuple(r*x for x in n); a,b=q(A,u),q(B,u)
            ma+=wa*a; mb+=wa*b; mab+=wa*a*b
        eq(ma,A[0][0]*t*t+ca*r*r);eq(mb,B[0][0]*t*t+cb*r*r)
        eq(mab-ma*mb,F(4,3)*t*t*r*r*bdot+F(2,15)*r**4*tr0)
        ea+=wr*ma; eb+=wr*mb; eab+=wr*mab
    m2=sum(w*t*t for w,t,r in rad); m4=sum(w*t**4 for w,t,r in rad)
    rhs=(m4-m2*m2)*(A[0][0]-ca)*(B[0][0]-cb)+F(4,3)*(m2-m4)*bdot+F(2,15)*(1-2*m2+m4)*tr0
    eq(eab-ea*eb,rhs)
    alpha=(1-m2)/3
    eq(ea,alpha*sum(A[i][i] for i in range(4))+(1-4*alpha)*A[0][0])
print(f'{checks} exact rational assertions PASS')
