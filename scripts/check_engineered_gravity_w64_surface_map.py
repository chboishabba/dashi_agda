#!/usr/bin/env python3
"""Validated Green-Picard enclosure of W62's surface boundary map.
No matched interior root claimed. Exact fixed-point interval arithmetic.
"""
from check_engineered_gravity_w63_fastflow import *

MU=Q('.2'); K=Q('.1'); Y=Q('.0014'); Z=Q('.0004'); M=Q('.0001')
VM=Q('.0403'); EPS=Q('.0043'); FM=1-2*M
H0=(EPS+MU*MU*(1-FM))*Y/FM+(2*M+VM*Y*Y/2)/FM*(Z+Y)

def intersect(a,b): return I.raw(max(a.lo,b.lo),min(a.hi,b.hi))
def sym(a): return I.raw(-a.hi,a.hi)
def ratio(q):
    # V'(q)/q, continuously extended at zero; no division by q.
    aq=alpha*q
    dq=alpha/f*(poly([I(Q(1,factorial(j+1))) for j in range(16)],aq)+I.raw(-1,1))
    assert Q(2)*Q(1,20)**16/factorial(17)<Q(1,S)
    d=q*dq; b=1+d; bp=alpha*ex(aq)/f
    P=poly(k[2:],d)+K9*d**7
    Pp=poly([j*k[j] for j in range(2,9)],d)+9*K9*d**7
    fac=fac0*ex(-2*aq)
    return fac*dq*(Pp*bp/b**4-4*P*d*bp/b**5-2*alpha*P*d/b**4)

def run(steps=1000,passes=10,mlo='0.000074',mhi='0.000075'):
    R=Q(50); h=R/steps; ms=I(mlo,mhi); assert ms.lo>=Q('.00005')*S and ms.hi<=Q('.00009')*S
    ek=ex(I(-K*h)); em=ex(I(-MU*h)); coeff=(1-em)/MU
    decay=[I(1)]; decaym=[I(1)]
    for j in range(steps):decay.append(decay[-1]*ek);decaym.append(decaym[-1]*em)
    y=[I.raw(0,(Y*decay[j]).hi) for j in range(steps)]
    yp=[sym(Z*decay[j]) for j in range(steps)]
    massbox=[I(Q(mlo),M) for j in range(steps)]
    # Cellwise enclosures of H and mass derivative, with W62 global bounds.
    rs=[I(1+j*h,1+(j+1)*h) for j in range(steps)]
    Htail=sym(H0*decay[-1]/(MU+K)); bound=[]
    for it in range(passes):
        H=[]; md=[]
        for j,r in enumerate(rs):
            q=y[j]/r; F=1-2*massbox[j]/r; assert F.lo>0
            V=I((Q(".0357")*q*q/2).bounds()[0],(VM*q*q/2).bounds()[1])
            t=yp[j]-q; B=(2*massbox[j]/r**2-r*V)/F
            delta=intersect(ratio(q)-MU**2,I(-EPS,EPS))
            H.append(intersect(y[j]*(delta+MU**2*(1-F))/F-B*t,sym(H0*decay[j])))
            tt=I(0,max(abs(t.lo),abs(t.hi))**2/Q(S*S)) if t.lo<=0<=t.hi else t*t
            md.append(F*tt/4+r*r*V/2)
        left=[I(0)]
        for v in H:left.append(em*left[-1]+coeff*v)
        right=[I(0)]*steps+[Htail]
        for j in reversed(range(steps)):right[j]=em*right[j+1]+coeff*H[j]
        # D_s + mu + 1 in dimensionless units is -B(0), since y(0)=.001.
        defect=-right[0]; bound.append(defect)
        newmass=ms
        for j in range(steps):
            # At every x in cell: left/right kernel integrals and the homogeneous factor.
            e=hull(em,I(1)); c=I.raw(0,coeff.hi)
            a=e*left[j]+c*H[j]; b=e*right[j+1]+c*H[j]
            ex0=hull(decaym[j],decaym[j+1]); reflected=ex0*right[0]
            hy=Q('.001')*ex0
            ynew=hy-(a+b-reflected)/(2*MU)
            ypnew=-MU*hy+(a-b-reflected)/2
            y[j]=intersect(y[j],ynew); yp[j]=intersect(yp[j],ypnew)
            nextmass=newmass+h*md[j]
            massbox[j]=intersect(massbox[j],hull(newmass,nextmass)); newmass=nextmass
        print('pass',it+1,'m_s',ms,'Robin defect',defect,'width',float(Q(defect.hi-defect.lo,S)),flush=True)
    out=bound[0]
    for v in bound[1:]:out=intersect(out,v)
    print('enclosed surface derivative',out-Q('.0012'), 'correction',out,flush=True)
    return out

if __name__=='__main__':
    steps=int(sys.argv[1]) if len(sys.argv)>1 else 1000
    passes=int(sys.argv[2]) if len(sys.argv)>2 else 10
    mlo=sys.argv[3] if len(sys.argv)>3 else '0.000074'
    mhi=sys.argv[4] if len(sys.argv)>4 else '0.000075'
    out=run(steps,passes,mlo,mhi)
    assert out.hi-out.lo < I('0.000002').hi
    print('PASS: uniform validated surface-map enclosure on selected mass interval; no global root')
