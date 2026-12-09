"""BR327 exact 16 source mixed stress values to ten covariant stresses.
Six metric-symmetry obstruction equations, nonzero ADM shift, full inverse.
Not an externally authenticated harmonic-port material constitutive law.
"""
import sympy as s

def run():
    a=s.Rational(7,5);h=s.diag(2,3,5)
    b=s.Matrix([s.Rational(1,7),-s.Rational(1,9),s.Rational(1,11)])
    g=s.zeros(4);g[0,0]=-a*a+(b.T*h*b)[0]
    g[0,1:4]=b.T*h;g[1:4,0]=h*b;g[1:4,1:4]=h
    assert g.det()!=0
    L=s.Matrix(4,4,lambda i,j:s.symbols('M%d%d'%(i,j)))
    T=g*L
    antisym=s.Matrix([T[i,j]-T[j,i] for i in range(4) for j in range(i+1,4)])
    unknown=list(L)
    J=antisym.jacobian(unknown)
    assert J.rank()==6 and len(antisym)==6
    # Original 10-dimensional physical source subspace from a symmetric
    # normal-frame rho/j_i/S_ij packet, no assumed vacuum or EOS.
    rho=s.Rational(8,7);j=s.Matrix([s.Rational(2,9),-s.Rational(1,8),s.Rational(3,13)])
    S=s.Matrix([[4,s.Rational(1,2),s.Rational(-1,3)],
                [s.Rational(1,2),5,s.Rational(1,4)],
                [s.Rational(-1,3),s.Rational(1,4),6]])
    n=s.Matrix([-a,0,0,0]); E=s.eye(4)[1:,:];E[:,0]=b
    qc=E.T*j
    original=rho*n*n.T+n*qc.T+qc*n.T+E.T*S*E
    M=g.inv()*original
    assert antisym.subs(dict(zip(unknown,list(M))))==s.zeros(6,1)
    assert g*M==original
    # Invert original BR283's den*T^mu{}_nu source packet, all 16 fields.
    den=a*s.sqrt(h.det());observed=den*M
    recovered=g*(observed/den)
    assert recovered==original
    normal=g.inv()*n
    rec_rho=(normal.T*recovered*normal)[0]
    rec_j=-normal.T*recovered*s.eye(4)[:,1:4]
    rec_S=s.eye(4)[:,1:4].T*recovered*s.eye(4)[:,1:4]
    assert s.simplify(rec_rho-rho)==0
    assert (rec_j-j.T).applyfunc(s.simplify)==s.zeros(1,3)
    assert rec_S==S
    # Arbitrary modification of a single face momentum violates physical
    # symmetric-stress consistency; it cannot be supplied as a port source.
    bad=observed.copy();bad[1,2]+=s.Rational(1,13)
    mismatch=g*bad/den
    assert mismatch!=mismatch.T
    assert antisym.subs(dict(zip(unknown,list(bad/den))))!=s.zeros(6,1)
    print('BR327 PASS full four-column U,F original-stress inverse and 6 independent metric-symmetry obstructions')
    print('BR327 PASS recovered density, all three momenta, all six spatial stress components and wrong-face refusal')
    print('BR327 HELD source-specific three-port coupling and normal physical stress exchange')

if __name__=='__main__':run()
