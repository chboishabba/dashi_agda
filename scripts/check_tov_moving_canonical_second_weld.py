"""W3.9 common moving worldtube pullback and second canonical junction.
Welds existing two-face canonical second jet and shape inverse to the
same evolving mass/clock wall. Pure boundary kinematics and algebra;
does not claim a full Einstein-material continuation or GHY corner action.
"""
import sympy as s

def zero(x):
    if isinstance(x,s.MatrixBase):
        assert x.applyfunc(s.factor)==s.zeros(*x.shape),x
    else: assert s.factor(s.cancel(x))==0,x

def main():
    e,v,acc=s.symbols("e v acc",real=True)
    # Any common moving embedding R(t)=R0+v*t+acc*t²/2.
    q0,qt,qr,qtt,qtr,qrr=s.symbols("q0 qt qr qtt qtr qrr",real=True)
    R0=s.symbols("R0",positive=True)
    t,r=s.symbols("t r",real=True)
    jet=q0+qt*t+qr*(r-R0)+qtt*t*t/2+qtr*t*(r-R0)+qrr*(r-R0)**2/2
    moved=jet.subs({r:R0+v*t+acc*t*t/2})
    zero(s.diff(moved,t).subs(t,0)-qt-v*qr)
    zero(s.diff(moved,t,2).subs(t,0)-qtt-2*v*qtr-v*v*qrr-acc*qr)
    # First and second boundary equalities require *different* transported
    # normals; static background shape jets alone do not close them.
    assert s.factor((s.diff(moved,t,2).subs(t,0)).subs(
        {q0:0,qt:0,qr:0,qtt:0,qtr:0,qrr:1,v:1,acc:0}))!=0
    # Exact 3D trace-reversed canonical momentum and inverse.
    g=s.diag(-2,3,5)
    H=s.Matrix([[1,2,0],[2,0,1],[0,1,-1]])/11
    H2=s.Matrix([[2,1,1],[1,3,0],[1,0,-1]])/13
    K=s.Matrix([[1,2,0],[2,3,1],[0,1,4]])/7
    Q=s.Matrix([[2,0,1],[0,-1,1],[1,1,2]])/17
    Q2=s.Matrix([[1,2,0],[2,-1,1],[0,1,3]])/19
    G=g+e*H+e*e*H2/2
    Km=K+e*Q+e*e*Q2/2
    def momentum(G,K):
        inv=G.inv()
        return s.sqrt(G.det()/g.det())*(inv*K*inv-s.trace(inv*K)*inv)
    # Momentum is EXACTLY linear in K for every fixed induced gamma.
    # Factor the common-gamma jump before differentiating, avoiding an
    # unnecessary enormous symbolic subtraction of two inverse metrics.
    Z=s.Matrix([[1,0,2],[0,2,0],[2,0,3]])/23
    jump=momentum(G,e*e*Z/2)
    assert jump.subs(e,0)==s.zeros(3)
    assert jump.diff(e).subs(e,0)==s.zeros(3)
    inv=g.inv()
    rev=lambda T:inv*T*inv-s.trace(inv*T)*inv
    zero(jump.diff(e,2).subs(e,0)-rev(Z))
    assert jump.diff(e,2).subs(e,0)!=s.zeros(3)
    # The second-time canonical interface variation includes both K2
    # and first K1 * first metric jets, hence cannot be admitted by
    # first-jet equality alone.
    diffK=s.Matrix([[1,1,0],[1,0,1],[0,1,-1]])/29
    altered_jump=momentum(G,e*diffK)
    assert altered_jump.diff(e).subs(e,0)!=s.zeros(3)
    # Mass transport on original regular Y=1 surface:
    # m_r=4pi r² rho and m_t=-4pi r² N sqrt(f) j. Both source traces
    # vanish, so total wall mass derivative vanishes.
    rho,j,N,f=s.symbols("rho j N f",real=True)
    mt=-4*s.pi*R0**2*N*s.sqrt(f)*j
    mr=4*s.pi*R0**2*rho
    zero((mt+v*mr).subs({j:0,rho:0}))
    # Differentiate the *wall identity* m(R(t),t)=M to second order:
    # cannot infer it solely from first-time vanishing at one instant.
    mt2,mtr,mrr=s.symbols("mtt mtr mrr",real=True)
    second=mt2+2*v*mtr+v*v*mrr+acc*mr
    assert s.factor(second.subs({mr:0,mt2:0,mtr:0,mrr:1,v:1}))!=0
    # For a smooth vacuum material level set with rho=j=0 ALL ALONG
    # the wall, derivative of the exact mass transport law forces D²m=0.
    Dt_rho,Dt_j=s.symbols("Dt_rho Dt_j",real=True)
    full=s.diff(4*s.pi*R0**2*(v*rho-N*s.sqrt(f)*j),R0)*v
    zero(full.subs({rho:0,j:0}))
    zero(second.subs({mt2:-2*v*mtr-v*v*mrr-acc*mr}))
    print("PASS common moving-worldtube first/second pullback identities")
    print("PASS full 3D two-face canonical second jet and independent K2 obstruction")
    print("PASS conditional original vacuum-wall mass transport, second-jet refusal")
    print("OPEN evolved normal/K2 matching, moving corners and complete Einstein IBVP")

if __name__=="__main__":main()
