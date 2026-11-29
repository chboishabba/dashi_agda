"""W5 exact singular principal cancellation for the original radial actions.
Consumes the W4 fixed-label equations; no uniform nonlinear existence claim.
"""
import sympy as s


def zero(v):
    if isinstance(v,s.MatrixBase):
        assert v.applyfunc(s.factor)==s.zeros(*v.shape),v
    else:assert s.factor(s.cancel(v))==0,v


def main():
    N,f,J=s.symbols('N f J',positive=True)
    Z=s.symbols('Z',real=True)
    A=N*s.Matrix([[Z,J],[f/J**3,Z]])
    P=s.diag(0,1)
    H=s.Matrix([[f/J**4,Z/J],[Z/J,1]])
    zero(H*A-A.T*H)
    X=f/J**2-Z**2
    zero(H.det()-X/J**2)
    a,b=s.symbols('a b',real=True)
    u=s.Matrix([a,b]); energy=(u.T*H*u)[0]
    zero(energy-(b+Z*a/J)**2-X*a*a/J**2)
    # For y=1-z, D~z, D_y/D=-1/z + O(1).
    # u_t + A*u_y = -(D_y/D) P*A*u + regular terms.
    # The differentiated weight contributes D_y H*A/2 to energy,
    # the leading singular source contributes -D_y sym(H*P*A).
    sym=lambda B:(B+B.T)/2
    zero(H*A/2-sym(H*P*A))
    H0=s.diag(f/J**4,1)
    assert s.factor((H0*A/2-sym(H0*P*A))[0,0])!=0
    # Exact characteristic speeds; zero determinant at a null material gradient.
    ell=s.symbols('ell',real=True)
    zero((A-ell*s.eye(2)).det()-((N*Z-ell)**2-N*N*f/J**2))
    zero(A.det()+N*N*X)
    # Actual material D=(1-y²) k(y,r) for both W4 action variants.
    y,r,lam=s.symbols('y r lam',positive=True)
    F=1-lam*(lam+2)*(y*y/3-y**4/5)
    c=lam*(1-y*y)/(16*s.pi)
    d=c*(lam+1+y*y)/F
    for D in (d,d+2*c*(y*y/r**2-1)/F):
        K=s.cancel(D/(1-y*y))
        zero(s.diff(D,y)/D+2*y/(1-y*y)-s.diff(K,y)/K)
        assert s.factor(K.subs({r:1,y:1,lam:s.Rational(1,10)}))>0
    # Mixed metric/radius variations in the singular C= X-L(Y,r).
    dj,dz,df,dr,Lr=s.symbols('dj dz df dr Lr',real=True)
    dC=df/J**2-2*f*dj/J**3-2*Z*dz-Lr*dr
    jhat=dj-J**3*(df/J**2-Lr*dr)/(2*f)
    zero(dC+2*f*jhat/J**3+2*Z*dz)
    # At any fixed positive timelike margin the transformed principal
    # energy is positive. Its derivatives and metric constraint terms
    # must still be bounded; the cancellation is not a graph estimate.
    print('PASS source-specific radial symmetrizer, signed velocity and singular weight cancellation')
    print('PASS metric/radius perturbation shear isolates actual Euler wall defect')
    print('OPEN uniform commuted graph bounds, centre, constraint/clock traces and existence')

if __name__=='__main__':main()
