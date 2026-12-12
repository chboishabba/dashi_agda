#!/usr/bin/env python3
"""W54 stationary prepared l=2 reduced block on retained W69 tubes.
Conditional on inherited matching and tube provenance; not accessible Hessian.
"""
import argparse, hashlib, json
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
import check_engineered_gravity_w63_fastflow as b
import check_engineered_gravity_w65_variation as f
I=b.I
HASH={3:'7d7133addd9d98a199172db81d60486cb2abbc266f1bf50e51bdef50707c9dc5',4:'e84bf6a7fe5231e9dda33863eb8696e53e7142420e20e59963395c2eefd0cb44'}

def identities():
    # Integration-by-parts pressure derivatives (boundary f=0).
    # div_p(p e) = 3e+p^2/e; div_p(p e_q)=3e_q-p^2 e_q/e^2.
    p,m,mq=sp.symbols('p m mq',positive=True);e=sp.sqrt(m*m+p*p);eq=m*mq/e
    assert sp.simplify(sp.diff(p**3*e,p)/p**2-3*e-p*p/e)==0
    assert sp.simplify(sp.diff(p**3*eq,p)/p**2-3*eq+p*p*eq/e**2)==0
    # Homogeneous W54 H=-2u, K'=-2u'-4u nu'-2q'Q.
    u,up,v,qp,nup,F,rho,pres,S,V,Vq,Vqq,rhon,Sn,Sq=sp.symbols('u up v qp nup F rho p S V Vq Vqq rhon Sn Sq')
    Cg=up+4*u*nup+2*qp*v
    dr=rhon*u+(Sn+S)*v;dp=-(rho+pres)*u-S*v
    rhsu=(dr+3*dp-2*Vq*v)/2-u*(rho+3*pres-2*V)+F*Cg*nup-F*up*nup
    rhsv=Vqq*v+Sn*u+Sq*v-2*u*(Vq+S)+F*Cg*qp-F*up*qp
    a=(rhon-3*(rho+pres))/2-(rho+3*pres-2*V)+4*F*nup*nup
    c=Sn-2*S-2*Vq+4*F*nup*qp; d=Vqq+Sq+2*F*qp*qp
    assert sp.expand(rhsu-a*u-c*v/2)==0
    assert sp.expand(rhsv-c*u-d*v)==0

def check(path,mode):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==HASH[mode]
    data=json.loads(raw);n=data['steps'];assert data['mode']==mode and n==2400 and data['radius']=='0.001115' and len(data['rows'])==n
    maxima=[Q(0)]*3
    for i,row in enumerate(data['rows']):
        r=I(Q(i,n),Q(i+1,n));q,nu,u,z=[I.raw(*a)*s for a,s in zip(row,f.scales)]; C,w,ec=[I.raw(*a) for a in row[4:]]
        F=1-2*r*r*u;N=b.ex(nu);A=N*b.sqrt(F);v=z/A;m,mq=b.mass(q,w);t=b.pos((ec/(N*m))**2-1);P=m*b.sqrt(t);vol=4*b.pi*P**3/3
        assert F.bounds()[0]>Q('.999') and t.bounds()[1]<Q('.05') and C.lo>0 and m.lo>0
        rho,p,S=b.matter(q,nu,C,w,ec);V,Vq=b.potential(q);nr=r*(u/F+(p-V)/(2*F)+r*r*v*v/4);qr=r*v
        aa=(C*N*4*b.pi*(m*m*P**3/3+2*P**5/5)/2+rho+3*p)*r*r
        dd=C*N*mq*mq*vol*r*r
        cc=(-C*N*m*mq*vol-2*S-2*Vq+4*F*nr*qr)*r*r
        bounds=[aa.bounds()[1],dd.bounds()[1],max(abs(x) for x in cc.bounds())]
        maxima=[max(a,c) for a,c in zip(maxima,bounds)]
    lim=[Q('.034'),Q('4.501'),Q('.543')];assert all(a<c for a,c in zip(maxima,lim))
    k=Q('4.54');a,d,c=lim;assert k>a and k>d and (k-a)*(k-d)>c*c/2
    print('PASS mode',mode,'cells',n,'upper bounds',*[float(x) for x in maxima],flush=True)
    return maxima

def global_bounds():
    # Exterior W62 |rq|<=.0014 exp(-.1(r-1)), r exp(-.1(r-1))<=10.
    # W72 flux bound |qprime|<=.0013/r², m<=.0001, V>=0.
    assert Q('.0001')/Q('.9998')+Q('.0013')**2/4<Q('.000102')
    # nuprime positive by W62, bound above as above; r>=1.
    assert 2*Q('.0403')*Q('.014')+4*Q('.000102')*Q('.0013')<Q('.002')
    # r² Vqq>=.0357 r² retained outside, a>=0; cross bounded separately.
    # Matrix in coordinates sqrt(2)u,Q: off diagonal c/sqrt(2).
    k=Q('4.54');floor=1-k/6;assert floor==Q(73,300)
    assert Q('.002')/6<k/6
    # Surface pullback W72: beta< -gamma, qprime<0, nuprime>0.
    # |U_s|<=|u|+.065|Q|, norm controls trace through l=2 harmonic extensions.
    assert Q('.000077')/Q('.999')/Q('.001198856221592')<Q('.065')
    assert (Q(1,2)+Q('.065')**2)/(5*Q('.999'))<Q('.32')**2
    assert Q('.32')/floor<Q('1.32')
    print('PASS global reduced stationary coercivity',str(floor),'and surface dual-response bound 1.32',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);args=p.parse_args();identities()
    for n in (3,4):check(args.root/f'mode{n}'/'tubes.json',n)
    global_bounds()
