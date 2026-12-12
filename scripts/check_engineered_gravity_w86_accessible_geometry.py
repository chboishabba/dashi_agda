"""W86: free metric energy-Casimir jets and prepared moving surface.
Symbolic identities, conditional coefficient bounds; not all-mode stability.
"""
import argparse,json
from pathlib import Path
from fractions import Fraction as F
import sympy as s


def zero(a):
    assert s.simplify(a)==0,a


def curvature_jets(h,k,x):
    """Affine metric path, coordinate Ricci jets; dimension independent."""
    n=len(x); ix=range(n); inv=h.inv(); K=inv*k; inv1=-K*inv;inv2=2*K*K*inv
    def conn(I,H):
        return [[[sum(I[a,d]*(s.diff(H[d,c],x[b])+s.diff(H[d,b],x[c])-s.diff(H[b,c],x[d]))/2 for d in ix) for c in ix] for b in ix] for a in ix]
    C=conn(inv,h); A=conn(inv,k); B=conn(inv1,h); D=conn(inv1,k); E=conn(inv2,h)
    C1=[[[A[a][b][c]+B[a][b][c] for c in ix] for b in ix] for a in ix]
    C2=[[[2*D[a][b][c]+E[a][b][c] for c in ix] for b in ix] for a in ix]
    def dr(P):return s.Matrix(n,n,lambda b,c:sum(s.diff(P[a][b][c],x[a])-s.diff(P[a][b][a],x[c]) for a in ix))
    def bil(P,Q):return s.Matrix(n,n,lambda b,c:sum(P[a][a][d]*Q[d][b][c]-P[a][c][d]*Q[d][b][a] for a in ix for d in ix))
    R=dr(C)+bil(C,C); R1=dr(C1)+bil(C1,C)+bil(C,C1); R2=dr(C2)+bil(C2,C)+2*bil(C1,C1)+bil(C,C2)
    return s.trace(inv*R),s.trace(inv1*R+inv*R1),s.trace(inv2*R+2*inv1*R1+inv*R2)


def spatial_energy_jet(h,k,x,q,eta,V,Vq,Vqq,N):
    """Second bulk variation per background volume of the lapse-weighted
    constraint Hamiltonian, excluding particles and ADM boundary term."""
    I=h.inv();K=I*k; j1=s.trace(K)/2;j2=s.trace(K)**2/4-s.trace(K*K)/2
    R,R1,R2=curvature_jets(h,k,x)
    a=s.Matrix([s.diff(q,z) for z in x]);b=s.Matrix([s.diff(eta,z) for z in x])
    g0=(a.T*I*a)[0];g1=(2*b.T*I*a-a.T*K*I*a)[0]
    g2=(2*b.T*I*b-4*b.T*K*I*a+2*a.T*K*K*I*a)[0]
    return N*(-(R2+2*j1*R1+j2*R)/2+g2/2+Vqq*eta**2+2*j1*(g1/2+Vq*eta)+j2*(g0/2+V))


def particle_energy_jet(h,k,p,m,mq,mqq,eta,f,d,N,C):
    """Second particle plus Casimir variation per canonical phase volume."""
    I=h.inv();K=I*k;e=s.sqrt(m*m+(p.T*I*p)[0])
    e1=(m*mq*eta-(p.T*K*I*p)[0]/2)/e
    e2=((mq*mq+m*mqq)*eta**2+(p.T*K*K*I*p)[0]-e1**2)/e
    return N*f*e2+2*N*d*e1+d*d/C


def jets():
    x=s.symbols('x',real=True); y,z,t=s.symbols('y z t',real=True)
    # Independent exact scalar curvature of a doubly warped metric.
    a=1+x*x; b=2+x; h=s.diag(1,a*a,b*b); k=s.diag(0,a*a*x,-b*b*x)
    R=curvature_jets(h,k,(x,y,z)); A=a*s.sqrt(1+t*x);B=b*s.sqrt(1-t*x)
    direct=-2*(s.diff(A,x,2)/A+s.diff(B,x,2)/B+s.diff(A,x)*s.diff(B,x)/(A*B))
    for i in range(3):zero(R[i]-s.diff(direct,t,i).subs(t,0))
    # General affine metric volume, covector mass shell and scalar energy jets.
    h=s.Matrix([[2,1,0],[1,3,0],[0,0,2]]); k=s.Matrix([[1,2,1],[2,-1,0],[1,0,2]])
    inv=h.inv(); K=inv*k; I=(h+t*k).inv(); p=s.Matrix([1,2,-1]);a=s.Matrix([2,-1,3]);b=s.Matrix([-1,1,2]);m,mq,mqq,eta=s.symbols('m mq mqq eta',real=True)
    j1=s.trace(K)/2;j2=s.trace(K)**2/4-s.trace(K*K)/2
    vol=s.sqrt((h+t*k).det()/h.det());zero(s.diff(vol,t).subs(t,0)-j1);zero(s.diff(vol,t,2).subs(t,0)-j2)
    e=s.sqrt(m*m+(p.T*inv*p)[0]);e1=(m*mq*eta-(p.T*K*inv*p)[0]/2)/e
    e2=((mq*mq+m*mqq)*eta**2+(p.T*K*K*inv*p)[0]-e1**2)/e
    exact=s.sqrt((m+t*mq*eta+t*t*mqq*eta**2/2)**2+(p.T*I*p)[0]);zero(s.diff(exact,t).subs(t,0)-e1);zero(s.diff(exact,t,2).subs(t,0)-e2)
    grad=(a+t*b).T*I*(a+t*b);g0=(a.T*inv*a)[0];g1=(2*b.T*inv*a-a.T*K*inv*a)[0];g2=(2*b.T*inv*b-4*b.T*K*inv*a+2*a.T*K*K*inv*a)[0]
    V,Vq,Vqq=s.symbols('V Vq Vqq',real=True);pot=V+t*Vq*eta+t*t*Vqq*eta**2/2
    zero(s.diff(vol*(grad[0]/2+pot),t,2).subs(t,0)-(g2/2+Vqq*eta**2+2*j1*(g1/2+Vq*eta)+j2*(g0/2+V)))
    # Particle energy in canonical phase measure has no volume variation.
    f,d,N,C=s.symbols('f d N C',positive=True);zero(s.diff(N*(f+t*d)*exact+t*t*d*d/(2*C),t,2).subs(t,0)-particle_energy_jet(h,k,p,m,mq,mqq,eta,f,d,N,C))
    # Actual assembled scalar+curvature integrand on the independent warped path.
    h=s.diag(1,(1+x*x)**2,(2+x)**2);k=s.diag(0,(1+x*x)**2*x,-(2+x)**2*x)
    directL=s.sqrt(1-t*t*x*x)*(-direct/2+(2*x+t)**2/2+V+t*Vq*x+t*t*Vqq*x*x/2)
    zero(spatial_energy_jet(h,k,(x,y,z),x*x,x,V,Vq,Vqq,1)-s.diff(directL,t,2).subs(t,0))
    return 10


def tt_lift():
    r,m,F0,rho,p,V,v=s.symbols('r m F rho p V v',real=True)
    Fn=m/r**3+(p-V)/2+F0*v*v/4
    gap=(rho+3*p-2*V)/2-3*Fn
    zero(gap-(rho/2+V/2-3*m/r**3-3*F0*v*v/4))
    # r² |Hess(N)/N anisotropic eigenvalue| from W66/W62, no derivative tubes.
    interior=F('.012508')/2+F('.001')/2+3*F('.0005')+3*F('.04')**2/4
    exterior=F('.0403')*F('.0014')**2/4+3*F('.0001')+3*F('.0013')**2/4
    assert max(interior,exterior)<F('.01')
    hardy=4*F('1.002'); coerc=1-hardy*F('.001');bound=F('.01')*hardy/(8*coerc)
    assert bound<F('.0051')
    return {'anisotropic_hessian_r2_upper':str(max(interior,exterior)),'conformal_gradient_relative_upper':str(bound)}


def orbit():
    phi=s.symbols('phi',real=True);p2=lambda x:(3*x*x-1)/2
    # At equator Lhat_z=cos(phi), p_y=p_t cos(phi), p_z=p_t sin(phi).
    avg=lambda u:s.integrate(s.expand_trig(u),(phi,0,2*s.pi))/(2*s.pi)
    zero(avg(p2(s.cos(phi)))-s.Rational(1,4))
    zero(avg(s.cos(2*phi)*p2(s.cos(phi)))-s.Rational(3,8))
    zero(p2(0)*avg(s.cos(2*phi)*p2(s.cos(phi)))+s.Rational(3,16))
    return '-3/16'


def surface():
    t,r,th,ph,eps=s.symbols('t r theta phi eps',real=True);F0,N,H,K,u=[s.Function(k)(r) for k in ('F','N','H','K','u')];Y=(3*s.cos(th)**2-1)/2;z=s.Function('zeta')(th)
    # Static physical graph r=R+eps*z(theta). Differentiate before pullback.
    # Level-set gradient n_r, n_theta, with common positive outward normal.
    g=s.diag(-N*N*(1+2*eps*u*Y),(1+eps*H*Y)/F0,r*r*(1+eps*K*Y),r*r*s.sin(th)**2*(1+eps*K*Y));gi=g.inv();coords=(t,r,th,ph)
    grad=s.Matrix([0,1,-eps*s.diff(z,th),0]);normal=grad/s.sqrt((grad.T*gi*grad)[0]);tang=[s.Matrix([1,0,0,0]),s.Matrix([0,eps*s.diff(z,th),1,0]),s.Matrix([0,0,0,1])]
    ind=s.Matrix(3,3,lambda i,j:(tang[i].T*g*tang[j])[0]);d2=s.diff(z,th,2)
    def gamma(a,b,c):return sum(gi[a,d]*(s.diff(g[d,c],coords[b])+s.diff(g[d,b],coords[c])-s.diff(g[b,c],coords[d]))/2 for d in range(4))
    # Only diagonal mixed entries required; tangential off-diagonal zero by static axial symmetry.
    base=[s.sqrt(F0)*s.diff(N,r)/N,s.sqrt(F0)/r,s.sqrt(F0)/r]
    expect=[s.sqrt(F0)*(s.diff(u,r)-H*s.diff(N,r)/(2*N))*Y,s.sqrt(F0)*(s.diff(K,r)/2-H/(2*r))*Y-d2/(r*r*s.sqrt(F0)),s.sqrt(F0)*(s.diff(K,r)/2-H/(2*r))*Y-s.cot(th)*s.diff(z,th)/(r*r*s.sqrt(F0))]
    for i in range(3):
        a=tang[i];cov=-sum(normal[j]*(sum(gamma(j,b,c)*a[b]*a[c] for b in range(4) for c in range(4))+(eps*d2 if j==1 and i==1 else 0)) for j in range(4));mix=cov/ind[i,i]
        # positive F,N,r chart; simplify square roots using F>0 via replacement
        pos=s.Symbol('Fpos',positive=True)
        zero((mix.subs(eps,0)-base[i]).subs(F0,pos));zero((s.diff(mix,eps).subs(eps,0)-expect[i]).subs(F0,pos))
    # Scalar normal derivative and common conformal physical metric normal.
    q,Q=s.Function('q')(r),s.Function('Q')(r)
    nd=(normal.T*gi*s.Matrix([0,s.diff(q+eps*Q*Y,r),eps*Q*s.diff(Y,th),0]))[0]
    pos=s.Symbol('Fpos',positive=True);zero((s.diff(nd,eps).subs(eps,0)-s.sqrt(F0)*(s.diff(Q,r)-H*s.diff(q,r)/2)*Y).subs(F0,pos))
    return 7


def main():
    out={'curvature_and_energy_jet_checks':jets(),'free_TT_constraint':tt_lift(),'orbit_projected_anisotropy_factor':orbit(),'static_surface_checks':surface(),'physical_admission':False,'coercivity_of_full_Hessian':False}
    p=argparse.ArgumentParser();p.add_argument('--receipt',required=True);a=p.parse_args();data=json.dumps(out,indent=2)+'\n';Path(a.receipt).write_text(data);print(data,end='')
if __name__=='__main__':main()
