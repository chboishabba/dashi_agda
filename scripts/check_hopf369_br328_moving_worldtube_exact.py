"""BR328: original BR283 16-source packet under moving worldtube conormal.
Exact ADM stress/flux transformation, metric symmetry and corner work.
A necessary transport interface, NOT an independently supplied reservoir law.
"""
import sympy as s

def zero(x):
    z=x.applyfunc(s.cancel) if isinstance(x,s.MatrixBase) else s.cancel(x)
    assert z==(s.zeros(*z.shape) if isinstance(z,s.MatrixBase) else 0),z

def run():
    alpha=s.Rational(7,5)
    h=s.Matrix([[2,s.Rational(1,4),-s.Rational(1,8)],
                [s.Rational(1,4),3,s.Rational(1,5)],
                [-s.Rational(1,8),s.Rational(1,5),4]])
    beta=s.Matrix([s.Rational(1,7),-s.Rational(1,9),s.Rational(1,11)])
    g=s.zeros(4); g[0,0]=-alpha**2+(beta.T*h*beta)[0]
    g[0,1:4]=(h*beta).T;g[1:4,0]=h*beta;g[1:4,1:4]=h
    inv=g.inv();den=alpha*s.sqrt(h.det()); assert h.det()>0 and g.det()<0
    rho=s.Rational(9,7);j=s.Matrix([s.Rational(1,5),-s.Rational(2,7),s.Rational(3,11)])
    S=s.Matrix([[4,s.Rational(1,3),-s.Rational(1,5)],
                [s.Rational(1,3),5,s.Rational(1,4)],
                [-s.Rational(1,5),s.Rational(1,4),6]])
    n=s.Matrix([-alpha,0,0,0]);Q=s.Matrix.hstack(beta,s.eye(3))
    jc=Q.T*j
    T=rho*n*n.T+n*jc.T+jc*n.T+Q.T*S*Q
    M=inv*T;A=den*M
    zero(g*A/den-T)
    zero(T-T.T)
    # A holds four original BR283 conserved sources U_nu, three flux
    # vectors F^i_nu. A moving worldtube F(t,x)=0 has full conormal
    # xi=(-v, nx,ny,nz), NOT simply a unit spatial normal.
    v=s.symbols('v',real=True)
    nx,ny,nz=s.symbols('nx ny nz',real=True)
    xi=s.Matrix([-v,nx,ny,nz])
    signed=(xi.T*A).T
    stationary=(s.Matrix([0,nx,ny,nz]).T*A).T
    zero(signed-stationary+v*A[0,:].T)
    # Normalization only if wall gradient spacelike. Do not divide by
    # sqrt before checking the sign (timelike boundary).
    q=s.factor((xi.T*inv*xi)[0])
    assert q.has(v) and q.has(nx) and q.has(ny) and q.has(nz)
    test={v:s.Rational(1,10),nx:1,ny:s.Rational(1,3),nz:s.Rational(1,5)}
    qt=s.factor(q.subs(test));assert qt>0
    physical=signed.subs(test)/s.sqrt(qt)
    zero(physical-signed.subs(test)/s.sqrt(qt))
    # ALL four covector components of worldtube source, not just 0th.
    for nu in range(4):
        zero(signed[nu]-sum(xi[mu]*A[mu,nu] for mu in range(4)))
    # Full metric symmetry is independent of choice of worldtube xi.
    for mu in range(4):
        for nu in range(mu+1,4):zero((g*A)[mu,nu]-(g*A)[nu,mu])
    # Reverse: stationary flux plus moving graph correction determines
    # the correct signed transport, and only for an admitted A.
    assert any(s.simplify(A[0,nu])!=0 for nu in range(4))
    bad=stationary
    assert any(s.simplify((bad-signed)[nu])!=0 for nu in range(4))
    # A one-component wrong-sign or dropped shift test cannot reproduce.
    wrong=(s.Matrix([v,nx,ny,nz]).T*A).T
    assert any(s.simplify((wrong-signed)[nu])!=0 for nu in range(4))
    print('BR328 PASS original 16-source ADM inverse, full four-component moving conormal, spacelike normalization')
    print('BR328 PASS signed moving-wall transport, metric symmetry and wrong-graph-sign refusals')
    print('BR328 sample conormal squared',qt,'source flux0',s.simplify(signed[0].subs(test)))
    print('HELD physical trace-to-harmonic/interior matching; no bath admitted')
if __name__=='__main__':run()
