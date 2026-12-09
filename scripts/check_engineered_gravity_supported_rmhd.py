"""Prescribed periodic ideal-MHD kinematics and explicit complete-source support.
Flat dimensionless model, c=mu0=1; support has no derived constitutive action.
"""
import sympy as s
import numpy as np


def run():
    x,y,z,nx,ny=s.symbols('x y z nx ny',real=True)
    X=s.Matrix([x,y,z]);N=s.Matrix([nx,ny,0]);coords=list(X)
    w=s.Rational(1,5);b=s.Rational(1,10);a=s.Rational(1,50)
    dt=lambda v:w*(-ny*v.diff(nx)+nx*v.diff(ny))
    div=lambda v:sum(v[i].diff(coords[i]) for i in range(3))
    curl=lambda v:s.Matrix([v[2].diff(y)-v[1].diff(z),v[0].diff(z)-v[2].diff(x),v[1].diff(x)-v[0].diff(y)])
    dv=lambda S:s.Matrix([div(S[:,j]) for j in range(3)])
    zero=lambda v:all(s.expand(q)==0 for q in v) if isinstance(v,s.MatrixBase) else s.expand(v)==0
    r2=X.dot(X);f=(1-r2)**3
    A=b*f*N.cross(X);B=curl(A);v=w*s.Matrix([-y,x,0]);E=-v.cross(B)
    assert zero(div(B)) and zero(dt(B)+curl(E)) and zero(E.dot(B))
    rhoe=div(E);J=curl(B)-dt(E)
    assert zero(dt(rhoe)+div(J))
    u=(B.dot(B)+E.dot(E))/2;j=E.cross(B);S=u*s.eye(3)-B*B.T-E*E.T
    assert zero(dt(u)+div(j)+J.dot(E))
    assert zero(dt(j)+dv(S)+rhoe*E+J.cross(B))
    # Actual BR283 stiff-fluid stress map, q=1, C=1/2.
    q=s.S.One;C=s.Rational(1,2);p=(q*(1-v.dot(v))-C)/2
    rf=q-p;jf=q*v;Sf=q*v*v.T+p*s.eye(3)
    # Complete source has constant density, zero momentum and divergence-free stress.
    # The phase-dependent stress amplitude is chosen, NOT derived from the pump.
    Q=s.diag(-s.Rational(1,2),-s.Rational(1,2),1);H=s.hessian((1-r2)**4,coords)
    S0=s.Matrix(3,3,lambda i,j:sum(s.LeviCivita(i,k,l)*s.LeviCivita(j,m,n)*Q[l,n]*H[k,m] for k in range(3) for l in range(3) for m in range(3) for n in range(3)))
    ST=a*nx**2*S0;rs=4-rf-u;js=-jf-j;Ss=ST-Sf-S
    assert zero(dt(rs+rf+u)+div(js+jf+j)) and zero(dt(js+jf+j)+dv(Ss+Sf+S))
    # Independent analytic sufficient DEC: |v|<=.2, |B|<=8b, |E|<=.2|B|.
    ucap=(1+w*w)*(8*b)**2/2;jcap=w*(8*b)**2
    rmin=4-(1-s.Rational(23,100))-ucap
    jmax=w+jcap;smax=16*a+w*w+s.Rational(1,4)+ucap
    assert rmin>2*jmax+smax
    print('support DEC sufficient margin',float(rmin-2*jmax-smax),flush=True)
    # Source-native Maxwell and fluid exchange, NOT support constitutive closure.
    # At the boundary B,E and EM flux vanish; fluid v tangent, radial pressure
    # is cancelled in total traction by explicit support. Whole source is compact.
    F=s.lambdify((x,y,z,nx,ny),(rf,u,rs,js,Ss),'numpy')
    rng=np.random.default_rng(34);margin=1e9
    for _ in range(128):
        pos=rng.normal(size=3);pos=pos/np.linalg.norm(pos)*rng.random()**(1/3)
        phase=rng.uniform(0,2*np.pi);rf0,u0,r,jj,ss=F(*pos,np.cos(phase),np.sin(phase))
        jj=np.array(jj).ravel();ss=np.array(ss,float)
        margin=min(margin,float(r-2*np.linalg.norm(jj)-np.linalg.norm(ss,2)))
        assert abs(rf0+u0+r-4)<1e-12
    assert margin>0
    print('PASS exact ideal induction, charge, Maxwell work and force, total Ward; 128 support DEC samples, margin',margin,flush=True)
    print('OPEN physical controller action, stability, pump power and nonlinear Einstein evolution',flush=True)

if __name__=='__main__':run()
