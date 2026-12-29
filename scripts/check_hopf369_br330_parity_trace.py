"""BR330: exact SBP harmonic face-trace parity obstruction and dual trace.
The dual weighted trace is a TEST/OBSERVATION carrier, not an original
authenticated physical face measurement or a new harmonic state.
"""
import argparse
import sympy as s

def operators(n):
    dx=s.Rational(3,n-1);D=s.zeros(n)
    D[0,0]=-1/dx;D[0,1]=1/dx
    D[n-1,n-2]=-1/dx;D[n-1,n-1]=1/dx
    for i in range(1,n-1):D[i,i-1]=-1/(2*dx);D[i,i+1]=1/(2*dx)
    h=s.Matrix([dx/2 if i in (0,n-1) else dx for i in range(n)])
    l=s.Matrix([-1]+[2*(-1)**(i+1) for i in range(1,n-1)]+[(-1)**n])
    r=s.ones(n,1)
    assert D*r==s.zeros(n,1) and D.T*l==s.zeros(n,1)
    assert D.rank()==n-1
    return D,h,l,r

def run(n):
    D,h,l,r=operators(n)
    # For magnetic harmonic H_x=r(x) l(y) l(z), the opposing x-faces
    # integrate with transverse SBP quadrature h(y)h(z).
    L=(h.T*l)[0];L2=(h.T*(l.multiply_elementwise(l)))[0]
    ordinary=s.zeros(6,3);dual=s.zeros(6,3)
    for ax in range(3):
        for k,sgn in enumerate((-1,1)):
            ordinary[2*ax+k,ax]=sgn*L**2
            dual[2*ax+k,ax]=sgn*L2**2
    ordinary_rank=ordinary.rank();dual_rank=dual.rank()
    assert dual_rank==3 and L2>0
    if n%2==0:
        assert L==0 and ordinary_rank==0
    else:
        assert L==s.Rational(3,n-1) and ordinary_rank==3
    assert (ordinary.T*s.ones(6,1))==s.zeros(3,1)
    assert (dual.T*s.ones(6,1))==s.zeros(3,1)
    assert (dual.T*dual).det()!=0
    z=s.Matrix([s.Rational(2,7),-s.Rational(3,11),s.Rational(5,13)])
    measured=dual*z
    recovered=(dual.T*dual).inv()*dual.T*measured
    assert recovered==z
    if n%2==0:assert ordinary*z==s.zeros(6,1)
    # Work is NOT a scalar harmonic readout: a single scalar contracts z
    # and loses two directions, unlike rank-three conditional dual traces.
    p=s.Matrix([1,2,3]);assert p.T.rank()==1 and len(p.T.nullspace())==2
    print('BR330 exact n',n,'ordinary trace rank',ordinary_rank,'dual weighted rank',dual_rank,
          'transverse ordinary integral',L,'dual positive integral',L2,
          'reverse signed triple',list(recovered),'parity',n%2,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=5)
    a=p.parse_args();run(a.n)
