"""Exact conditional source-image frontier and separate stationary GR SI bound."""
import sympy as s


def zero(M):
    return all(s.simplify(x)==0 for x in M)


def frontier(H,B,R,C=None,W=None):
    """Hx=Bu, Cx=0, y=Rx; cost (x'Hx+u'Wu)/2.
    W denotes separately owned storage, never an assumed actuator cost.
    Exact rational fixtures; requires positive H and positive reduced cost.
    """
    assert H==H.T and H.is_positive_definite is True
    n,m=B.shape
    C=s.zeros(0,n) if C is None else C
    W=s.zeros(m) if W is None else W
    assert W==W.T and W.is_positive_semidefinite is True
    P=H.inv()*B
    basis=(C*P).nullspace()
    Z=s.Matrix.hstack(*basis) if basis else s.zeros(m,0)
    X=P*Z; L=R*X; Q=Z.T*(B.T*P+W)*Z
    if not Z.cols:return Z,X,L,Q,s.zeros(R.rows)
    if Q.is_positive_definite is not True:raise ValueError('quotient redundant free controls or supply owned storage')
    G=L*Q.inv()*L.T
    return Z,X,L,Q,G


def reverse(packet,y):
    Z,X,L,Q,G=packet
    for w in L.T.nullspace():
        if s.simplify(w.dot(y))!=0:return dict(witness=w,defect=s.simplify(w.dot(y)))
    if not L.rank():return dict(u=s.zeros(Z.rows,1),x=s.zeros(X.rows,1),energy=s.S.Zero)
    ids=list(L.T.rref()[1]);A=L[ids,:];b=y[ids,:]
    a=Q.inv()*A.T*(A*Q.inv()*A.T).inv()*b
    assert zero(L*a-y)
    return dict(u=Z*a,x=X*a,energy=s.factor(a.dot(Q*a)/2))


def exact():
    A,B,l,mu,phi,J,T=s.symbols('A B l mu phi J T',real=True)
    H=s.Matrix([[A,l],[l,B]])
    x=s.Matrix([phi,J]);E=x.dot(H*x)/2
    assert s.factor(E.subs(J,-l*phi/B)-(A-l*l/B)*phi**2/2)==0
    assert s.factor((A-l*l/B).subs(l*l,(A-mu)*(B-mu))-(mu+(A-mu)*mu/B))==0
    # Original radion/material port: first source fixed, incremental drive only second.
    D=A*B-l*l
    resp=H.inv()*s.Matrix([T,J]);target=s.Symbol('p')
    Jstar=(B*T-D*target)/l
    assert s.factor(resp[0].subs(J,Jstar)-target)==0
    assert s.factor((H.inv()*s.Matrix([0,1]))[0]+l/D)==0
    # Actual OCT effective Hessian example P024 (m²=4,n²=9,lambda=3).
    H=s.Matrix([[4,-3],[-3,9]]);R=s.Matrix([[1,0],[2,0]])
    pkt=frontier(H,s.Matrix([0,1]),R)
    v=reverse(pkt,s.Matrix([1,2]));assert v['u']==s.Matrix([9]) and v['x']==s.Matrix([1,s.Rational(4,3)]) and v['energy']==6
    bad=reverse(pkt,s.Matrix([1,0]));assert bad['defect']!=0 and zero(bad['witness'].T*pkt[2])
    blocked=reverse(frontier(H,s.Matrix([0,1]),R,s.Matrix([[0,1]])),s.Matrix([1,2]));assert blocked['defect']!=0
    both=frontier(H,s.eye(2),R);v=reverse(both,s.Matrix([1,2]));assert v['energy']==s.Rational(3,2) and v['x']==s.Matrix([1,s.Rational(1,3)])
    null=reverse(frontier(H,s.eye(2),R,s.Matrix([[0,1]])),s.Matrix([1,2]));assert null['energy']==2 and null['u']==s.Matrix([4,-3])
    # Exact dual bound and attaining source, simultaneous nuisance cancellation.
    H=s.Matrix([[5,1,1],[1,4,0],[1,0,3]]);B=s.eye(3);R=s.Matrix([[1,2,0],[0,1,1]])
    p=frontier(H,B,R,s.Matrix([[1,-1,0]]),s.eye(3));Z,X,L,Q,G=p
    w=s.Matrix([2,-1]);a=Q.inv()*L.T*w
    assert s.factor((w.dot(L*a))**2-a.dot(Q*a)*w.dot(G*w))==0
    rev=reverse(p,L*a);assert rev['energy']<=a.dot(Q*a)/2
    assert zero(s.Matrix([[1,-1,0]])*rev['x'])
    print('PASS exact joint image, dual attaining bound, reverse energy, rank and nuisance obstructions, radion Schur margin')


def si():
    # Stationary linearized GR, isolated complete DEC source; distance to support d.
    G=s.Rational('6.67430e-11');c=s.Integer(299792458);g=s.Rational('9.80665')
    E=g*c*c/(4*G);mass=E/c**2
    # Explicit point-monopole comparator and a purely illustrative 1 MJ budget.
    print('1g, distance 1m, optimistic DEC weak-field energy lower bound J',float(E))
    print('equivalent mass lower bound kg',float(mass),'monopole mass kg',float(g/G))
    print('1 MJ, distance 1m, weak-field acceleration upper bound m/s^2',float(4*G*10**6/c**2))
    assert mass==g/(4*G)
    # Virial identity integrand for compact support: div(x_i T_ij) = trace T + x_i div T.
    x=s.symbols('x:3');f=s.Function('f')(*x)
    lap=sum(s.diff(f,z,2) for z in x)
    S=s.Matrix(3,3,lambda i,j:(lap if i==j else 0)-s.diff(f,x[i],x[j]))
    assert zero([sum(s.diff(S[i,j],x[i]) for i in range(3)) for j in range(3)])
    assert s.simplify(sum(s.diff(sum(x[j]*S[i,j] for j in range(3)),x[i]) for i in range(3))-s.trace(S))==0
    print('PASS stationary compact stress virial integrand; bound excludes incident Earth, modified gravity, dynamic and exotic stress')


if __name__=='__main__':exact();si()
