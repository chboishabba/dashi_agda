"""TG146 finite exact endpoint-orbit controls, not continuous Wilson integration."""
from fractions import Fraction as F
from itertools import product
from math import prod

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# Two adjacent Z2 squares, actual shared edge 3; all seven links retained.
faces = ((0,1,2,3), (3,4,5,6))
states = list(product((-1,1), repeat=7))
def marks(x):
    p,q = (prod(x[i] for i in face) for face in faces)
    return p,q,p*q

def mag(x):
    return 2**sum(v==1 for v in marks(x)[:2])

def elec(x,y):
    return 3**sum(a==b for a,b in zip(x,y))

for seed in range(12):
    x0=states[(17*seed+3)%128]
    mask=tuple(sorted({seed%7,(seed+2)%7,(seed+3)%7,(seed+5)%7}))
    y0=tuple(-v if i in mask else v for i,v in enumerate(x0))
    p,q=states[(13*seed+9)%128],states[(29*seed+7)%128]
    signs=list(product((-1,1),repeat=len(mask)))
    rows={}
    for s in signs:
        x=list(x0); y=list(y0)
        for k,i in enumerate(mask):
            if s[k]<0: x[i],y[i]=y[i],x[i]
        x,y=tuple(x),tuple(y)
        weights=[elec(x,z)*mag(z)**2*elec(z,y) for z in states]
        Z=sum(weights)
        m=tuple(F(sum(w*marks(z)[j] for w,z in zip(weights,states)),Z) for j in range(3))
        W=elec(p,x)*mag(x)**2*mag(y)**2*elec(y,q)
        a=tuple(F(h+k)-2*l for h,k,l in zip(marks(x),marks(y),m))
        v=tuple(F(h-k,2) for h,k in zip(marks(x),marks(y)))
        rows[s]=(Z,m,W,a,v)
    Z,m,*_=rows[signs[0]]
    den=sum(row[2] for row in rows.values())
    for s,(zz,mm,w,a,v) in rows.items():
        neg=tuple(-t for t in s)
        _,_,ww,aa,vv=rows[neg]
        check(zz==Z and mm==m)
        check(a==aa and v==tuple(-t for t in vv))
        # Global reflection cancels the endpoint spatial factor.
        xx=list(x0); yy=list(y0)
        for k,i in enumerate(mask):
            if s[k]<0: xx[i],yy[i]=yy[i],xx[i]
        check(F(w,ww)==F(elec(p,xx)*elec(yy,q),elec(p,yy)*elec(xx,q)))
        # Character expansion of all three loop marks, including shared-edge cancellation.
        for j,face in enumerate((faces[0],faces[1],(0,1,2,4,5,6))):
            c=prod(x0[i] for i in face)
            chi=prod(s[k] for k,i in enumerate(mask) if i in face)
            parity=(-1)**sum(i in face for i in mask)
            check(a[j]==c*chi*(1+parity)-2*m[j])
            check(v[j]==F(c*chi*(1-parity),2))
    for j in range(3):
        av=F(sum(w*a[j] for _,_,w,a,v in rows.values()),den)
        vv=F(sum(w*v[j] for _,_,w,a,v in rows.values()),den)
        pair_a=pair_v=bound1=bound2=F(0)
        for s in signs:
            if s[0]!=1: continue
            _,_,w,a,v=rows[s]
            ww=rows[tuple(-t for t in s)][2]
            mass=F(w+ww,den); bias=F(w-ww,w+ww)
            pair_a+=mass*a[j]; pair_v+=mass*bias*v[j]
            bound1+=mass*v[j]**2; bound2+=mass*bias**2
        check(av==pair_a and vv==pair_v)
        check(vv**2<=bound1*bound2)
print(f'{checks} exact rational assertions PASS')
