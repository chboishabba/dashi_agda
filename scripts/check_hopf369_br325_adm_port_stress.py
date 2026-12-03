"""BR325: exact ADM stress-to-conservative boundary interface, with shift.
Symbolic source algebra; no independent physical harmonic reservoir.
"""
import sympy as s

def run():
    a=s.symbols('alpha',positive=True)
    x,y,z=s.symbols('hx hy hz',positive=True)
    b=s.Matrix(s.symbols('b0:3',real=True))
    j=s.Matrix(s.symbols('j0:3',real=True))
    rho=s.symbols('rho',real=True)
    h=s.diag(x,y,z)
    S=s.Matrix(3,3,lambda i,k:s.Symbol('S%d%d'%(min(i,k),max(i,k)),real=True))
    g=s.zeros(4);g[0,0]=-a*a+(b.T*h*b)[0]
    g[0,1:4]=b.T*h;g[1:4,0]=h*b;g[1:4,1:4]=h
    I=s.zeros(4);I[0,0]=-1/a**2;I[0,1:4]=b.T/a**2
    I[1:4,0]=b/a**2;I[1:4,1:4]=h.inv()-b*b.T/a**2
    assert (I*g).applyfunc(s.factor)==s.eye(4)
    n=s.Matrix([-a,0,0,0]);E=s.eye(4)[1:,:];E[:,0]=b
    q=E.T*j
    T=rho*n*n.T+n*q.T+q*n.T+E.T*S*E
    normal=I*n
    assert s.simplify((normal.T*g*normal)[0]+1)==0
    assert s.simplify((normal.T*T*normal)[0]-rho)==0
    assert (normal.T*T*s.eye(4)[:,1:4]+j.T).applyfunc(s.factor)==s.zeros(1,3)
    assert (s.eye(4)[:,1:4].T*T*s.eye(4)[:,1:4]-S)==s.zeros(3)
    mixed=I*T;den=a*s.sqrt(x*y*z)
    U0=s.factor(den*mixed[0,0]);F0=s.Matrix([s.factor(den*mixed[i,0]) for i in (1,2,3)])
    expectedU=s.sqrt(x*y*z)*(-a*rho+b.dot(j))
    assert s.factor(U0-expectedU)==0
    wrong=s.factor(U0+a*s.sqrt(x*y*z)*rho)
    assert s.simplify(wrong-b.dot(j)*s.sqrt(x*y*z))==0
    assert s.simplify(wrong.subs({b[0]:1,b[1]:0,b[2]:0,j[0]:1,j[1]:0,j[2]:0}))!=0
    # Full rank coordinate source has essential shift/stress dependencies.
    assert any(s.simplify(F0[i].diff(S[i,i]))!=0 for i in range(3))
    dmetric=s.Matrix(4,4,lambda i,k:s.Symbol('dg%d%d'%(min(i,k),max(i,k)),real=True))
    contra=I*T*I
    power=sum(contra[i,k]*dmetric[i,k] for i in range(4) for k in range(4))/2
    assert s.simplify(power.subs({v:0 for v in dmetric.free_symbols}))==0
    assert s.simplify(s.diff(power,dmetric[0,0])-contra[0,0]/2)==0
    # Stress work and surface energy flux are distinct dual observables.
    assert s.simplify(F0[0].diff(S[0,0]))!=0
    print('BR325 PASS nonorthogonal ADM normal decomposition, original U0/F0 conserved stress, shift correction, metric-jet work')
    print('BR325 shift-dependent energy-density correction',wrong)
    print('BR325 HELD physical reservoir/port-to-stress intertwiner, full 3D source and normal transport')
    return U0,F0

if __name__=='__main__':run()
