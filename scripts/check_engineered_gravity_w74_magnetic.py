#!/usr/bin/env python3
"""W52 magnetic weak inverse and signed flat-profile residual on W69 tubes."""
import argparse, hashlib, json
from pathlib import Path
from fractions import Fraction as Q
import sympy as s
import check_engineered_gravity_w63_fastflow as b
import check_engineered_gravity_w65_variation as f
I=b.I
HASH={3:'7d7133addd9d98a199172db81d60486cb2abbc266f1bf50e51bdef50707c9dc5',4:'e84bf6a7fe5231e9dda33863eb8696e53e7142420e20e59963395c2eefd0cb44'}
def absup(x):return max(map(abs,x.bounds()))
def root(x):return b.sqrt(I(x)).bounds()[1]
def run(rootdir,mode):
    raw=(rootdir/f'mode{mode}'/'tubes.json').read_bytes();assert hashlib.sha256(raw).hexdigest()==HASH[mode]
    data=json.loads(raw);n=data['steps'];assert data['mode']==mode and n==2400 and len(data['rows'])==n
    rows=[]; hmax=Q(0); Pmin=Q(1);Kmin=Q(1)
    for i,row in enumerate(data['rows']):
        r=I(Q(i,n),Q(i+1,n));q,nu,u,z=[I.raw(*a)*v for a,v in zip(row,f.scales)];C,w,ec=[I.raw(*a) for a in row[4:]]
        F=1-2*r*r*u;N=b.ex(nu);A=N*b.sqrt(F);W=N/b.sqrt(F);Z=(1+(b.ex(b.alpha*q)-1)/b.f)**3
        rho,p,S=b.matter(q,nu,C,w,ec);h=b.pos(W*p);P=A*Z;K=W*Z
        lo,hi=h.bounds();mid=Q(round((lo+hi)*10**12/2),10**12);assert mid>=0
        rows.append((mid,h-mid,P-1,K-1))
        hmax=max(hmax,hi);Pmin=min(Pmin,P.bounds()[0]);Kmin=min(Kmin,K.bounds()[0])
    assert min(Pmin,Kmin)>Q('.999')
    # Exact flat Green profile for cell-constant h; regular centre and decaying 1/r tail.
    pre=[Q(0)]; suf=[Q(0)]*(n+1)
    for i,(h,*_) in enumerate(rows):
        l,r=Q(i,n),Q(i+1,n);pre.append(pre[-1]+h*(r**5-l**5)/5)
    for i in reversed(range(n)):
        l,r=Q(i,n),Q(i+1,n);suf[i]=suf[i+1]+rows[i][0]*(r*r-l*l)/2
    surface=pre[-1]/3; coef=Q(0);force=Q(0);en=Q(0);signed=I(0);dual=Q(0)
    for i,(h,dh_i,dP_i,dK_i) in enumerate(rows):
        dh,dP,dK=map(absup,(dh_i,dP_i,dK_i))
        l,r=Q(i,n),Q(i+1,n);J=I(suf[i+1],suf[i]);R=I(l,r)
        if i:
            U=I(pre[i],pre[i+1])/(R*R)
        else:U=I(0,h*r**3/5)
        ar=(U+R*J)/3;ap=(-U+2*R*J)/3
        aa,bb=absup(ar),absup(ap)
        coef+=(dP*dP*bb*bb+2*dK*dK*aa*aa)/n
        force+=dh*dh*(r**7-l**7)/14
        en+=(bb*bb+2*aa*aa)/n
        # flat surface adjoint w=r²/3 inside, 1/(3r) outside.
        signed+=dh_i*(r**5-l**5)/15-(dP_i*ap*2*R/3+2*dK_i*ar*R/3)/n
        dual+=(4*dP*dP+2*dK*dK)*(r**3-l**3)/27
    # W62/W70: outside 0<=q<=.001, A,W in [.999,1.001], Z<=1.025? use 1.03.
    assert Q('1.001')*Q('1.009')**3<Q('1.03')
    coef+=Q('.03')**2*surface**2;en+=surface**2
    # Exterior integral with a0=surface/r and w=1/(3r).
    signed-=I('-.001','.03')*surface/3
    dual+=Q('.03')**2/9
    res=root(coef)+root(force);err=res/Q('.999')
    trace=err/b.sqrt(I(3)).bounds()[0]
    assert surface>trace
    lo,hi=surface-trace,surface+trace
    sl,sh=signed.bounds();rem=root(dual)*err
    lo=max(lo,surface+sl-rem);hi=min(hi,surface+sh+rem)
    assert 0<lo<=hi
    print('signed surface correction',float(sl),float(sh),'remainder',float(rem),flush=True)
    print('mode',mode,'cells',n,'hmax',float(hmax),'flat surface',float(surface),'coefficient residual',float(root(coef)),'source residual',float(root(force)),'energy error',float(err),'surface enclosure',float(lo),float(hi),flush=True)
    return dict(mode=mode,cells=n,hmax=str(hmax),flat_surface=str(surface),residual=str(res),energy_error=str(err),surface_lo=str(lo),surface_hi=str(hi),flat_energy_upper=str(root(en)))

def identities():
    r,a,ap,app,F,Fp,Z,Zp,nu,p,g=s.symbols('r a ap app F Fp Z Zp nu p g',positive=True)
    J=2*g*Z*F*ap**2/3; Jp=2*g*((Zp*F+Z*Fp)*ap**2+2*Z*F*ap*app)/3
    B=4*g*Z*a*ap/(3*r*r)
    eq=2*a/(F*r*r)-r*r*p/(F*Z)-(nu+Fp/(2*F)+Zp/Z)*ap
    D=(Jp/2-J*(nu+1/r)-B).subs(app,eq)
    assert s.simplify(D+J*(Zp/(2*Z)+2*nu+1/r)+2*g*r*r*p*ap/3)==0
    # Flat Green identity for constant source and matched exterior.
    h=s.symbols('h',positive=True);v=h*(r*r/6-r**4/10)
    assert s.simplify(-s.diff(v,r,2)+2*v/r**2-h*r*r)==0
    assert s.simplify(v.subs(r,1)-h/15)==0 and s.diff(v,r).subs(r,1)==-h/15
    # Six-line golden receiver frame: recover actual symmetric traceless tensor.
    t=(1+s.sqrt(5))/2; ns=[(1,t,0),(-1,t,0),(0,1,t),(0,-1,t),(t,0,1),(t,0,-1)]
    qs=[s.Matrix(n)*s.Matrix(n).T/(1+t*t)-s.eye(3)/3 for n in ns]
    for i in range(6):
        for j in range(6):assert s.simplify(s.trace(qs[i]*qs[j])-(s.Rational(4,5)*int(i==j)-s.Rational(2,15)))==0
    print('PASS exact magnetic forcing cancellation, flat Green control, golden receiver Gram',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);p.add_argument('--receipt',type=Path);args=p.parse_args();identities();out=[run(args.root,n) for n in (3,4)]
    if args.receipt:args.receipt.write_text(json.dumps(out,indent=2)+'\n')
