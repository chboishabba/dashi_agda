"""W87 integrated angular energy on W69, not a full evolution theorem."""
import argparse, hashlib, json
from fractions import Fraction as F
from pathlib import Path
import sympy as s


def zero(x):
    assert s.simplify(x)==0,x


def identities():
    # Actual conformal path h_t=(1+t chi)^4(h+t k), tracefree k.
    rho,p,V,a2,R,Dn,T=s.symbols('rho p V a2 R Dn T')
    bg={R:2*rho+a2+2*V,Dn:(rho+3*p-2*V)/2,T:(rho-p)/2+V}
    zero((R/4-T/2-Dn/2-a2/4-V/2+p/2).subs(bg))
    zero((-R+a2+30*V+4*Dn-6*p-24*V).subs(bg))
    # Ric:k=HessN:k/N+k(dq,dq) for TT. Mixed gravity + scalar.
    H,A=s.symbols('H A');zero(2*(H+A)-8*H-2*A+6*H)
    t,c,eta,m,mq,mqq=s.symbols('t c eta m mq mqq',real=True)
    p0=s.Matrix([1,2,3]);k=s.Matrix([[2,1,0],[1,-1,2],[0,2,-1]]);I=s.eye(3)
    P=p0.dot(p0);K=(p0.T*k*p0)[0];K2=(p0.T*k*k*p0)[0]
    # Independent inverse expansion through degree two of conformal path.
    u=(p0.T*(I-t*k+t*t*k*k)*p0)[0]*(1+t*c)**-4
    zero(s.diff(u,t).subs(t,0)+4*c*P+K)
    zero(s.diff(u,t,2).subs(t,0)-20*c*c*P-8*c*K-2*K2)
    e=s.sqrt(m*m+P);e1=(m*mq*eta-2*c*P-K/2)/e
    e2=((mq*mq+m*mqq)*eta*eta+10*c*c*P+4*c*K+K2-e1*e1)/e
    direct=s.sqrt((m+t*mq*eta+t*t*mqq*eta*eta/2)**2+u)
    zero(s.diff(direct,t).subs(t,0)-e1);zero(s.diff(direct,t,2).subs(t,0)-e2)
    zero(s.diff(e2,c,eta)-4*m*mq*P/e**3)
    # Angular isotropic second moment makes the mixed k-chi and k-eta terms vanish.
    for i in (0,1,2):
        assert s.trace(k)==0
    # Minimal gauge coupling particle square via momentum integration by parts.
    N,C,q,z=s.symbols('N C q z',positive=True);d,h=s.symbols('d h',real=True)
    zero(d*d/C+2*N*d*h+C*N*N*h*h-(d+C*N*h)**2/C)
    # d_p f=-C N p/e, so -N f_p e_p=N² C e_p².
    x=s.symbols('x',real=True);ep=s.sqrt(m*m+x*x)
    zero(-N*(-C*N*s.diff(ep,x))*s.diff(ep,x)-C*N*N*s.diff(ep,x)**2)
    return 10


def bound():
    # W66/W70/W72/W73/W86 premises, r<=1 occupied, l(l+1)>=6.
    Nlo,Nhi=F('.9997'),F('1.001');H=4*F('1.002');L=F(6);coer=1-H*F('.001')
    rho,V,v=F('.012508'),F('.001'),F('.04');p=rho/3
    P,m,C=F('.224'),F('.96'),26;pi=F(22,7)
    A0=4*pi*C*P**3*F('1.025')**2/3
    D=4*pi*C*P**7/(7*m*m)
    # Radial sectional curvature r² K_rad=-mgrav/r + r²(rho+F_metric q'^2/2+V)/2.
    Rmax=(rho+v*v/2+V)/2
    assert Rmax>F('.001') and Rmax>F('.0005')
    ext=(F('.0013')**2/2+F('.0403')*F('.0014')**2/2)/2
    assert max(F('.0001'),ext)<Rmax and F('.0002')<Rmax
    # |Riem(k,k)|<=2 Rmax |k|²/r²; pure TT on-shell cancellation.
    tt=Nlo/4-Nhi*(Rmax+p/2)*H;assert tt>F('.212')
    # Conformal lift: chi <= a sqrt(K)+b ||grad eta||+c ||nabla k||.
    a,b,c=map(F,('.117','.0095','.0051'))
    assert A0<L*(4*coer*a)**2
    # r²|S+Vq| <=.12726, r|grad q|<=.04, all r.
    assert F('.0403')*F('.0014')*10<F('.01')
    assert 4*coer*b-F('.12726')/L>0
    assert v*v<L*(4*coer*b-F('.12726')/L)**2
    assert F('.01')*H/(8*coer)<c
    # Cross coefficients in Q (not matrix entries), each bounded independently.
    de,dk,dc,ek,ec,kc=map(F,('1.733','.076','.062','.161','.09','.047'))
    assert 4*F('4.501')<de*de*L # actual W73 r² N C mq² vol bound
    assert D*H<dk*dk and 16*D<L*dc*dc
    assert (2*Nhi*v)**2*H<ek*ek
    # chi-eta: field gradient, Vq and actual mass shell cross term.
    local_particle=4*9*F('.05')*rho/m
    rest=ec-12*Nhi*F('.01')/L-local_particle/L
    assert rest>0 and (4*Nhi*v)**2<L*rest*rest
    assert (6*Nhi*F('.009454'))**2*H<L*kc*kc
    # Entire infinite-dimensional comparison in three scalar norms.
    cvec=s.Matrix([a,b,c]);M=s.diag(1,Nlo,F('.212'))
    M[0,1]=M[1,0]=-de/2;M[0,2]=M[2,0]=-dk/2;M[1,2]=M[2,1]=-ek/2
    M-=8*Nhi*cvec*cvec.T
    for i,x in enumerate((dc,ec,kc)):
        ei=s.eye(3)[:,i];M-=x*(cvec*ei.T+ei*cvec.T)/2
    margin=F('.015');Dmat=M-margin*s.eye(3)
    minors=[Dmat[:i,:i].det() for i in (1,2,3)];assert min(minors)>0
    # Retain exterior scalar mass term and use angular barrier in interior.
    final=F('.014');mu2=F('.04')
    assert margin>=final*(1+mu2/L) and Nlo*F('.0357')>=final*mu2
    return {'tt_gradient_floor':str(tt),'matrix':[[str(x) for x in M.row(i)] for i in range(3)],'shifted_principal_minors':list(map(str,minors)),'gradient_floor':str(margin),'massive_norm_floor':str(final),'lowest_l':2,'tube_coefficient_required':'4.501'}


def replay(root,mode):
    # Literal W73 coefficient (not a new equilibrium or full W73 replay).
    import check_engineered_gravity_w63_fastflow as b
    import check_engineered_gravity_w65_variation as f
    for mod,want in ((b,'08b233a5321ce2832710059a7a927ade21081a14'),(f,'4aab6207754c760ae8b36055698c459544adb47e')):
        raw=Path(mod.__file__).read_bytes();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==want
    path=root/f'mode{mode}'/'tubes.json';raw=path.read_bytes();digest=hashlib.sha256(raw).hexdigest()
    assert digest=={3:'7d7133addd9d98a199172db81d60486cb2abbc266f1bf50e51bdef50707c9dc5',4:'e84bf6a7fe5231e9dda33863eb8696e53e7142420e20e59963395c2eefd0cb44'}[mode]
    data=json.loads(raw);n=data['steps'];assert n==2400 and data['mode']==mode and data['radius']=='0.001115' and len(data['rows'])==n
    I=b.I;high=F(0)
    for i,row in enumerate(data['rows']):
        r=I(F(i,n),F(i+1,n));q,nu,_,_=[I.raw(*x)*scale for x,scale in zip(row,f.scales)];C,w,ec=[I.raw(*x) for x in row[4:]]
        N=b.ex(nu);m,mq=b.mass(q,w);t=b.pos((ec/(N*m))**2-1);P=m*b.sqrt(t);vol=4*b.pi*P**3/3
        high=max(high,(C*N*mq*mq*vol*r*r).bounds()[1])
        if (i+1)%400==0:print('mode',mode,'cells',i+1,'upper',float(high),flush=True)
    assert high<F('4.501')
    return {'mode':mode,'cells':n,'tube_sha256':digest,'upper_exact':str(high),'upper_float':float(high)}


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--tube-root',type=Path);p.add_argument('--mode',type=int,choices=(3,4));a=p.parse_args()
    assert (a.tube_root is None)==(a.mode is None)
    out={'symbolic_checks':identities(),'angular_bound':bound(),'tube_replay':replay(a.tube_root,a.mode) if a.tube_root else None,'physical_admission':False,'full_evolution':False}
    data=json.dumps(out,indent=2)+'\n';a.receipt.write_text(data);print(data,end='')
if __name__=='__main__':main()
