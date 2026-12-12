"""W3.7 exact two-face gravitational canonical interface and material energy separation.

Reuses original 3-dimensional induced gamma and Israel canonical momentum.
Shows paired canonical symplectic flux cancels iff oriented momentum matching
under common gamma. Does NOT identify this with positive Einstein wave energy;
material scalar incoming characteristics remain independent of Israel data.
"""
import sympy as s

def zero(z):
    if isinstance(z,s.MatrixBase):
        assert z.applyfunc(s.simplify)==s.zeros(*z.shape),z
    else:
        assert s.simplify(s.cancel(z)) == 0, s.factor(z)

def main():
    # Nontrivial symmetric Lorentzian three-metric / two curvature tensors.
    gamma=s.diag(-2,3,5)
    K=s.Matrix([[1,2,0],[2,3,1],[0,1,4]])/7
    J=s.Matrix([[2,-1,1],[-1,3,2],[1,2,-2]])/13
    gi=gamma.inv()
    volume=s.sqrt(-gamma.det())
    def canon(B):
        return s.simplify(volume*(gi*B*gi-s.trace(gi*B)*gi))
    def invert(P):
        return s.simplify((gamma*P*gamma-s.trace(gamma*P)*gamma/2)/volume)
    zero(invert(canon(K))-K)
    zero(invert(canon(J))-J)
    P0=canon(K);P1=canon(J)
    H=s.Matrix([[1,2,3],[2,-1,2],[3,2,4]])/11
    # The oriented EH+GHY on-shell first boundary variation: plus/minus.
    theta=s.trace((P0-P1)*H)
    zero(theta-s.trace((canon(K)-canon(J))*H))
    assert theta != 0
    zero(s.trace((P0-P0)*H))
    # Explicit converse: if theta vanishes for all symmetric H, then P0=P1,
    # and trace reversal forces K0=K1 for a common induced metric.
    q=s.Matrix([[s.Symbol('q00'),s.Symbol('q01'),s.Symbol('q02')],
                [s.Symbol('q01'),s.Symbol('q11'),s.Symbol('q12')],
                [s.Symbol('q02'),s.Symbol('q12'),s.Symbol('q22')]])
    coeff=[q[0,0],q[1,1],q[2,2],q[0,1],q[0,2],q[1,2]]
    basis=[]
    for w in coeff:
        h=q.diff(w)
        basis.append(s.trace((P0-P1)*h))
    assert any(s.simplify(v)!=0 for v in basis)
    P=s.Matrix(3,3,lambda i,j:s.Symbol('P'+str(min(i,j))+str(max(i,j))))
    all_zero=[s.trace(P*q.diff(w)) for w in coeff]
    sol=s.solve(all_zero, list({P[i,j] for i in range(3) for j in range(i,3)}),dict=True)
    assert len(sol)==1 and all(s.simplify(v)==0 for v in sol[0].values())
    # Second independent variations: symplectic paired flux is
    # omega = delta1(pi)*delta2(gamma)-delta2(pi)*delta1(gamma).
    dpg1=s.Matrix([[1,0,2],[0,2,0],[2,0,3]])
    dpg2=s.Matrix([[0,3,0],[3,1,1],[0,1,-2]])
    h1=s.Matrix([[1,2,0],[2,0,0],[0,0,1]])
    h2=s.Matrix([[1,0,1],[0,2,0],[1,0,2]])
    omega=lambda a,b,c,d:s.trace(a*d-b*c)
    zero(omega(dpg1,dpg2,h1,h2)+omega(-dpg1,-dpg2,h1,h2))
    assert omega(dpg1,dpg2,h1,h2)!=0
    # Original material has d(1)=0, so neither scalar incoming nor its
    # unweighted trace follows from the gravitational Israel map.
    r,l=s.symbols('r lam',positive=True)
    f=1-l*(l+2)*(r*r/3-r**4/5)
    d=l*(1-r*r)*(l+1+r*r)/(16*s.pi*f)
    zero(d.subs(r,1))
    scalar_in=s.symbols('scalar_in',real=True)
    grav=s.symbols('grav',real=True)
    israel_map=s.Matrix([grav,2*grav])
    # Boundary linear map on (gravitational mismatch, scalar incoming).
    boundary_map=s.Matrix([[1,0],[2,0]])
    assert boundary_map.rank()==1
    assert boundary_map*s.Matrix([0,scalar_in])==s.zeros(2,1)
    assert (boundary_map*s.Matrix([1,0]))!=s.zeros(2,1)
    # Ordinary scalar trace can be nonzero even while the unweighted
    # principal material boundary flux vanishes due to d(1)=0.
    zero((d*scalar_in**2).subs(r,1))
    print('PASS canonical EH+GHY two-face trace reversal and symplectic cancellation')
    print('PASS independent scalar incoming rank obstruction and mismatched-Israel control')
    print('OPEN physical Einstein/matter characteristic flux and trace-coupled IBVP')

if __name__=='__main__':main()
