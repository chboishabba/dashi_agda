"""W89: common W69/W87/W88 norm, canonical transport and moving flux.
Conditional exact algebra/bounds, not a native evolution or nonlinear stability run.
"""
import argparse, json, hashlib, zipfile
from fractions import Fraction as F
from pathlib import Path
import sympy as s


def zero(x):
    assert s.simplify(x)==0,x


def norm_bounds():
    fmin=F('.999'); Nlo=F('.9997'); Wmax=F('1.001'); Amax=F('1.025')
    H=F('4.008'); co=1-H*F('.001'); mu=F('.2'); rho=F('.012508'); v=F('.04')
    pmax=F('.224'); mmin=F('.96'); Cvol=4*F(22,7)*26*pmax**3/3; A0=Cvol*Amax**2
    # Physical scalar/gradient norms and flat areal radial norms.
    conv=F('1.001'); assert conv**4*fmin>1
    # All-radius background derivative controls from Einstein and scalar rows.
    V=F('.001'); p=rho/3
    nrad=(F('.0005')+(p+V)/2+v*v/4)/fmin
    frad=F('.001')+rho+v*v/2+V
    assert nrad<F('.004') and frad<F('.016')
    Vext=F('.0403')*F('.0014')**2/2; vext=F('.0013')
    assert (F('.0001')+Vext/2+vext*vext/4)/fmin<F('.004')
    assert F('.0002')+vext*vext/2+Vext<F('.016')
    # r^2 |S+Vq| <= .12726; r^2 |q'| <= .04 on support, .0013 exterior.
    S=F('.12726'); assert F('.0403')*F('.0014')*10<S
    assert S/fmin+v*(1+F('.004')+F('.016')/(2*fmin))<F('.17')
    # Radial mass constraint and the forward Hardy inequality.
    a,b=F('2.4'),F('1.4'); c=2*Wmax/fmin
    assert c*c*A0<a*a and c*(S/mu+v)<b
    # Backward Hardy for chi= -sqrt(F)/4 int_r^inf u/(s sqrt(F)) ds.
    chi0=F('.501'); assert 4*fmin*chi0**2>1
    chi1=F('.26'); assert F(1,4)+F('.016')/(2*fmin)*chi0<chi1
    ar,br=chi1*a,chi1*b
    # Canonical spatial shift g=xi P_r, xi= +/-2r chi, fixed covectors.
    z=pmax*pmax
    d1=2*z/mmin
    d0=2*(2*z+F('.004')*Amax*Amax+9*v+F('.016')*z/(2*fmin))/mmin
    kg=F('2.3'); assert Cvol*conv*(d1+2*d0)**2<kg*kg
    sg=F('.8'); assert 2*v+4*F('.17')+4*mu*v<sg
    # Reverse conformal constraint bound, physical Hardy and norm conversion.
    ac,bc=F('.7'),F('.2')
    assert A0*H*(conv/(4*co))**2<ac*ac
    # sqrt(H)<2.003 and physical eta-gradient <=conv*Yflat.
    assert F('2.003')**2>H
    assert conv**2*(S*H+v*F('2.003'))/(4*co)<bc
    # Norm equivalence for whole pair, use rational Cauchy bounds.
    # inverse: Uflat <= .624 XA + .364 YA; forward: .7 XC + .2 YCflat.
    inv=F(3); fwd=F(3)
    assert (kg*kg+sg*sg)*(ar*ar+br*br)<(inv/conv-1)**2
    assert (kg*kg+sg*sg)*(ac*ac+bc*bc)<(fwd/conv-1)**2
    floor=F('.014'); radial=F('.131')/inv**2
    assert radial>floor and F('.049')>floor
    return dict(areal_mass_bound=[str(a),str(b)],inverse_lift=[str(ar),str(br)],forward_lift=[str(ac),str(bc)],gauge_kinetic_bound=str(kg),gauge_scalar_bound=str(sg),two_sided_norm_factor=str(inv),radial_common_floor=str(radial),common_spatial_floor=str(floor))


def identities():
    r=s.symbols('r',positive=True); F0=s.Function('F')(r); chi=s.Function('chi')(r); q=s.Function('q')(r)
    xi=-2*r*chi; hrr=1/F0
    # Areal spatial gauge: Lie derivative of rr and angular metric.
    zero(4*chi*r*r+xi*s.diff(r*r,r))
    u=-(4*chi*hrr+xi*s.diff(hrr,r)+2*hrr*s.diff(xi,r))/hrr
    zero(u-(4*r*s.diff(chi,r)-2*r*chi*s.diff(F0,r)/F0))
    zero(4*r*s.sqrt(F0)*s.diff(chi/s.sqrt(F0),r)-u)
    # Fixed covector generator derivative, including angular momentum.
    P,L=s.symbols('P L',real=True); N=s.Function('N')(r); m=s.Function('m')(r)
    e=s.sqrt(m*m+F0*P*P+L*L/r**2); H0=N*e
    g=xi*P; pb=lambda a,b:s.diff(a,r)*s.diff(b,P)-s.diff(a,P)*s.diff(b,r)
    zero(pb(g,H0)-N/e*(F0*P*P*s.diff(xi,r)-xi*(s.diff(N,r)/N*e*e+m*s.diff(m,r)+s.diff(F0,r)*P*P/2-L*L/r**3)))
    # Linearized Vlasov: d=-C Dg and g_t+Dg=H1 imply exact transport.
    t=s.symbols('t',real=True); C=s.symbols('C',positive=True); gen=s.Function('gen')(t,r,P)
    D=lambda a:pb(a,H0); d=-C*D(gen); H1=s.diff(gen,t)+D(gen)
    zero(s.diff(d,t)+D(d)+C*D(H1))
    # Canonical finite-dimensional algebraic pairing; constraint multipliers
    # contribute only through constraint defect, not assumed zero.
    J=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
    Lm=s.diag(2,2,3,0); B=s.Matrix([[0,0,1,0]]); z=s.Matrix(s.symbols('z:4')); lam=s.symbols('lam')
    zero((z.T*Lm*J*Lm*z)[0]); zero((z.T*Lm*J*B.T)[0]); assert B*J*B.T==s.zeros(1)
    # A non-invariant constraint cannot be silently discarded.
    Lbad=s.eye(4); assert s.expand((z.T*Lbad*J*B.T)[0])!=0
    # Maximal lapse weak form: gradient metric-volume derivative.
    eps,a,b=s.symbols('eps a b',real=True); h=s.diag(2,3,5); k=s.Matrix([[a,b,1],[b,2,0],[1,0,-1]])
    I=h.inv(); vol=s.sqrt((h+eps*k).det()/h.det()); v=s.Matrix([1,2,3]); w=s.Matrix([2,-1,1]);
    zero(s.diff(vol*(v.T*(h+eps*k).inv()*w)[0],eps).subs(eps,0)-(v.T*(s.trace(I*k)*I/2-I*k*I)*w)[0])
    # Moving graph flux in arbitrary coordinates: graph pullback of current 3-form.
    jt,jr,ja,jb,Rt,Ra,Rb=s.symbols('jt jr ja jb Rt Ra Rb');
    T=s.Matrix([[1,0,0],[Rt,Ra,Rb],[0,1,0],[0,0,1]])
    # orientation chosen positive radial outward; signed cofactor of graph.
    normal=s.Matrix([(-1)**(i+1)*T.extract([j for j in range(4) if j!=i],range(3)).det() for i in range(4)])
    zero((normal.T*s.Matrix([jt,jr,ja,jb]))[0]-(jr-Rt*jt-Ra*ja-Rb*jb))
    # Original F8 fixed collar principal characteristic flux identity.
    Rl,Ll,N0,g0=s.symbols('R L N g',real=True); v0=(Rl+Ll)/2; w0=(Rl-Ll)/2
    zero(N0*(Rl**2-Ll**2)/4-N0*v0*w0)
    zero((N0*(Rl**2-Ll**2)/4).subs(Ll,Rl-2*g0)-N0*(Rl-g0)*g0)
    assert s.expand(N0*(Rl-g0)*g0)!=0
    # Cutoff augmented particle integrand: value and first variation vanish at support edge.
    E,Ec,f,df,dE,C0=s.symbols('E Ec f df dE C',real=True); expr=(E-Ec)*f+f*f/(2*C0)
    zero(expr.subs({E:Ec,f:0}));zero((s.diff(expr,E)*dE+s.diff(expr,f)*df).subs({E:Ec,f:0}))
    return {'radial_coordinate_and_generator':'exact','linear_vlasov_transport':'exact','canonical_pairing_and_negative_control':'exact','maximal_lapse_weak_jet':'exact','moving_graph_flux':'exact','F8_principal_flux':'exact','occupied_edge_augmented_density':'exact'}


def archive(path):
    raw=path.read_bytes(); sha=hashlib.sha256(raw).hexdigest(); assert sha=='10230abd5e14a03fd5c7692f0329ea598ebf2f6a120978098af32096f0bdcf9e'
    with zipfile.ZipFile(path) as z:
        assert z.testzip() is None; manifest=json.loads(z.read('SHA256.json')); assert len(manifest)==29
        for name,digest in manifest.items(): assert hashlib.sha256(z.read(name)).hexdigest()==digest
    return {'sha256':sha,'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'members':31,'manifest_verified':29}


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--archive',type=Path);a=p.parse_args()
    out={'norms':norm_bounds(),'identities':identities(),'archive':archive(a.archive) if a.archive else None,'native_evolution':False,'nonlinear_stability':False,'physical_admission':False}
    data=json.dumps(out,indent=2)+'\n';a.receipt.write_text(data);print(data,end='')
if __name__=='__main__':main()
