"""TG147 exact finite controls; not continuous Wilson integration."""
from fractions import Fraction as F
from itertools import product
from math import prod

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1


def avg(rows, fn):
    return sum(w * fn(x) for w, x in rows) / sum(w for w, x in rows)


def cov(rows, fn, gn):
    return avg(rows, lambda x: fn(x)*gn(x)) - avg(rows, fn)*avg(rows, gn)


# Original adjacent-square shared-edge geometry, finite Z2 control.
faces = ((0,1,2,3), (3,4,5,6), (0,1,2,4,5,6))
states = list(product((-1,1), repeat=7))

def marks(x):
    return tuple(prod(x[i] for i in face) for face in faces)


def mag(x):
    return 2**sum(v==1 for v in marks(x)[:2])


def electric(x,y):
    return 3**sum(a==b for a,b in zip(x,y))


for seed in range(12):
    x0=states[(17*seed+3)%128]
    mask=tuple(sorted({seed%7,(seed+2)%7,(seed+3)%7,(seed+5)%7}))
    y0=tuple(-v if i in mask else v for i,v in enumerate(x0))
    p,q=states[(13*seed+9)%128],states[(29*seed+7)%128]
    rows=[]
    for s in product((-1,1),repeat=len(mask)-1):
        sig=(1,)+s
        x=list(x0); y=list(y0)
        for k,i in enumerate(mask):
            if sig[k]<0: x[i],y[i]=y[i],x[i]
        x,y=tuple(x),tuple(y)
        mid=[(F(electric(x,z)*mag(z)**2*electric(z,y)),marks(z)) for z in states]
        m=tuple(avg(mid,lambda z:z[i]) for i in range(3))
        C=tuple(tuple(cov(mid,lambda z:z[i],lambda z:z[j]) for j in range(3)) for i in range(3))
        fx,fy=marks(x),marks(y)
        e=tuple(F(a+b,2) for a,b in zip(fx,fy))
        v=tuple(F(a-b,2) for a,b in zip(fx,fy))
        a=tuple(2*(ee-mm) for ee,mm in zip(e,m))
        W=electric(p,x)*mag(x)*mag(y)*electric(y,q)
        Wr=electric(p,y)*mag(x)*mag(y)*electric(x,q)
        tau=F(W-Wr,W+Wr)
        ap=tuple(tuple(F(fx[i]*fx[j]+fy[i]*fy[j])-2*avg(mid,lambda z:z[i]*z[j]) for j in range(3)) for i in range(3))
        vp=tuple(tuple(F(fx[i]*fx[j]-fy[i]*fy[j],2) for j in range(3)) for i in range(3))
        for i,j in product(range(3),repeat=2):
            check(ap[i][j]==m[i]*a[j]+m[j]*a[i]+a[i]*a[j]/2+2*v[i]*v[j]-2*C[i][j])
            check(vp[i][j]==e[i]*v[j]+e[j]*v[i])
        rows.append((F(W+Wr)*sum(w for w,_ in mid),(m,C,e,v,a,tau,ap,vp)))
    # One fixed orbit; identity also holds after any mixture of orbit posteriors.
    c=tuple(avg(rows,lambda r:r[0][i]) for i in range(3))
    A=tuple(avg(rows,lambda r:r[4][i]) for i in range(3))
    V=tuple(avg(rows,lambda r:r[5]*r[3][i]) for i in range(3))
    B=avg(rows,lambda r:r[5]**2)
    for i,j in product(range(3),repeat=2):
        Gamma=avg(rows,lambda r:r[1][i][j])+cov(rows,lambda r:r[0][i],lambda r:r[0][j])
        R=(avg(rows,lambda r:r[6][i][j])-c[i]*A[j]-c[j]*A[i])/2-A[i]*A[j]/4
        G=avg(rows,lambda r:r[3][i]*r[3][j])
        H=cov(rows,lambda r:r[2][i],lambda r:r[2][j])
        check(Gamma+R==G+H)
    for u in product(range(-2,3),repeat=3):
        vs=lambda r:sum(t*z for t,z in zip(u,r[3]))
        es=lambda r:sum(t*z for t,z in zip(u,r[2]))
        check(sum(t*z for t,z in zip(u,V))**2<=B*avg(rows,lambda r:vs(r)**2))
        check(cov(rows,es,es)>=0)

# Exact spectral form of the integrated midpoint covariance budget.
# Positive eigenvalues, symmetric marks, equal and unequal padding.
for lam,l,r in product(((F(1),F(4,5),F(1,3)),(F(1),F(9,10),F(9,10))),range(1,6),range(1,6)):
    for h in range(1,8):
        pairs=list(product(range(3),repeat=2))
        m={(i,j):lam[i]**(l+1)*lam[j]**(r+1)*F((i+j+h)%5-2) for i,j in pairs}
        A={(i,j):lam[i]**l*lam[j]**r*(lam[i]-lam[j])**2*F((i+j+h)%5-2) for i,j in pairs}
        V={(i,j):lam[i]**l*lam[j]**r*(lam[j]**2-lam[i]**2)*F((i+j+h)%5-2)/2 for i,j in pairs}
        check(sum(m[k]*A[k] for k in pairs)+sum(a*a for a in A.values())/4==sum(v*v for v in V.values()))

# Abstract conditional two-point middle law: all product accelerations vanish,
# yet an unequal endpoint orientation bias produces nonzero velocity.
x,y=F(1),F(-1)
for tau in (F(1,3),F(2,3),F(99,100)):
    for n in range(1,9):
        check(x**n+y**n-2*(x**n+y**n)/2==0)
    check(tau*(x-y)/2!=0)
print(f'{checks} exact rational assertions PASS')
