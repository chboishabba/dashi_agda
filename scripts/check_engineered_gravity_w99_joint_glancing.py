"""Exact frozen flat wall Schur identities; NOT curved collar uniform admission."""
import argparse,json
from pathlib import Path
import sympy as S


def exact():
    z,k,lam,K,w=S.symbols('z k lam K w',nonzero=True)
    u,v1,v2,v=S.symbols('u v1 v2 v');m=S.Matrix([u,v1,v2,v]);I=S.I
    E=S.diag(-1,1,1,1,1);h=S.zeros(5)
    dr=w*I*k*v+K*z*u;dp=w*I*k*v/3+K*z*u
    T=S.diag(-dr,dp,dp,dp)
    for i,vi in enumerate((v1,v2,v),1):
        T[0,i]=-w*z*vi-(K*I*k*u if i==3 else 0);T[i,0]=-T[0,i]
    dn=2*E[:4,:4]*(-3*T+S.trace(T)*S.eye(4))
    h[:4,:4]=-dn/lam;h[4,4]=S.trace(E[:4,:4]*h[:4,:4])
    assert h==h.T
    # Exact wall-normal gauge, and all tangent harmonic rows on decaying mode.
    tr=S.trace(E*h);C=-z*h[0,:].T+I*k*h[3,:].T-lam*h[4,:].T-S.Matrix([z,0,0,I*k,-lam])*tr/2
    red=lambda x:S.factor(S.cancel(x.subs(z**2,lam**2-k**2)))
    # Reduce polynomial numerator modulo z²+k²-lambda², not a branch division.
    def norm(x):
        a,b=S.fraction(S.cancel(x));return S.factor(S.rem(a,z*z+k*k-lam*lam,z)/b)
    C=C.applyfunc(norm)
    D=z*z+k*k/3
    target=S.Matrix([-6*K*lam*u,-6*w*z*z*v1/lam,-6*w*z*z*v2/lam,-6*w*D*v/lam,0]).applyfunc(norm)
    assert C==target
    acc=S.Matrix([-z*(h[0,0]+S.trace(h[1:4,1:4]))/2+I*k*h[0,3],z*h[1,0],z*h[2,0],z*h[3,0]+I*k*(-S.trace(h[1:4,1:4])/6-h[0,0]/2)])
    a=S.diag(z*z+k*k,z*z,z*z,D)*m-acc
    clock=(lam**3+8*K*lam**2-2*K*k*k)*u/lam
    fluid=((lam*D-6*w*z*z-4*w*k*k)/lam)*v
    expected=S.Matrix([clock,z*z*(1-6*w/lam)*v1,z*z*(1-6*w/lam)*v2,fluid])
    assert (a-expected).applyfunc(norm)==S.zeros(4,1)
    # Direct consumer inverses: no division by acoustic det or clock polynomial.
    assert norm(a[0]+(lam+8*K)*C[0]/(6*K)+2*K*k*k*u/lam)==0
    assert norm(a[3]-(1-lam/(6*w))*C[3]+2*w*k*k*v/lam)==0
    for i in (1,2):assert norm(a[i]-C[i]-z*z*m[i])==0
    # Flat halfspace kernel excluded for Re z>0, lambda!=0: clock via C0;
    # transverse via a-C; longitudinal via k!=0 pair, k=0 via C3.
    # The W98 tangential-energy completion creates an unsigned trace expense.
    A,B,N,c,q=S.symbols('alpha beta N c q',real=True)
    Pt,Pn,P=S.symbols('Pt Pn P',real=True)
    r=Pt+N*Pn;l=Pt-N*Pn
    assert S.expand(-c*c*q*q*(A*r+B*l)*P+(A+B)*c*c*q*q*Pt*P+(A-B)*N*c*c*q*q*Pn*P)==0
    # Boundary-layer sequence P=e^{-kn}: k²|P(0)|² / integral(k²P²+Pn²)=k.
    x=S.symbols('x',nonnegative=True);q=S.symbols('q',positive=True)
    e=S.integrate(2*q*q*S.exp(-2*q*x),(x,0,S.oo));assert S.simplify(q*q/e)==q
    return dict(exact_checks=7,flat_joint_kernel_excluded=True,clock='lambda^3+8K lambda^2-2K k^2',fluid='lambda*(z^2+k^2/3)-6w z^2-4w k^2',boundary_trace_ratio='k',curved_uniform_admission=False,physical_admission=False)


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args();out=exact();a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
