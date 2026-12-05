"""Exact trace inversion and projective 6+4 chart; no PDE convergence claim."""
from itertools import product, permutations
import sympy as s

def zero(x):
    assert x.applyfunc(s.expand)==s.zeros(*x.shape) if isinstance(x,s.MatrixBase) else s.expand(x)==0

def vec(M):
    return s.Matrix([M[i,j] for i in range(M.rows) for j in range(i,M.cols)])

def trace_map(g):
    n=g.rows
    bases=[]
    for i in range(n):
        for j in range(i,n):
            e=s.zeros(n);e[i,j]=e[j,i]=1;bases.append(e)
    J=s.Matrix.hstack(*[vec(g)*s.trace(g.inv()*e) for e in bases])
    return J

def trace_geometry():
    J=trace_map(s.diag(-1,1,1)); I=s.eye(6)
    zero(J*J-3*J);zero((I-J)*(I-J/2)-I)
    assert J.rank()==1 and (I-J).det()==-2
    for n in range(1,21):
        S=I+sum((J**k for k in range(1,n+1)),s.zeros(6))
        zero(S-I-(3**n-1)*J/2)
        zero(S-(I-J/2)-3**n*J/2)
        zero((I-J)*S-I+3**n*J)
    # Mod 3: unnormalised trace map survives as a nonzero nilpotent.
    mod3=lambda M:M.applyfunc(lambda a:int(a)%3)
    assert mod3(J)!=s.zeros(6) and mod3(J*J)==s.zeros(6)
    zero(mod3((I-J)*(I+J)-I))
    J4=trace_map(s.diag(-1,1,1,1)); I4=s.eye(10)
    zero(J4*J4-4*J4);zero((I4-J4/2)**2-I4)
    assert (I4-J4/4).rank()==9
    # Actual common-normal Israel/harmonic chart factors through 4D trace reversal.
    h=s.diag(-1,1,1); g=s.diag(1,-1,1,1)
    A=s.Matrix(3,3,lambda i,j:s.Symbol('a%d%d'%(min(i,j),max(i,j))))
    b=s.Matrix(s.symbols('b:3')); c=s.Symbol('c'); tau=s.trace(h.inv()*A)
    H=s.zeros(4);H[0,0]=c;H[0,1:]=b.T;H[1:,0]=b;H[1:,1:]=A
    R=H-g*s.trace(g.inv()*H)/2
    B=A-h*tau; C=(c-tau)/2
    zero(R[1:,1:]+h*R[0,0]-B);zero(R[1:,0]-b);zero(R[0,0]-C)
    Arec=B-h*s.trace(h.inv()*B)/2
    zero(Arec-A);zero(2*C+s.trace(h.inv()*Arec)-c)
    coords=list(vec(A))+list(b)+[c]
    out=s.Matrix([*vec(B),*b,C]);assert out.jacobian(coords).det()==-1
    print('PASS 3D canonical trace inverse, 20 exact finite residuals, mod-3 nonsplit trace, 4D involution and 6+4 square')

def projective():
    axes=[s.Matrix(v) for v in product((-1,0,1),repeat=3) if any(v) and next(x for x in v if x)!=-1]
    faces=[v for v in axes if sum(x!=0 for x in v)==2]
    corners=[v*int(s.prod(v)) for v in axes if all(v)]
    assert [sum(sum(x!=0 for x in v)==k for v in axes) for k in (1,2,3)]==[3,6,4]
    F=s.Matrix.hstack(*[vec(v*v.T) for v in faces]); H=s.Matrix.hstack(*[s.Matrix([1,*v]) for v in corners])
    assert abs(F.det())==16 and abs(H.det())==16
    zero(H*H.T-4*s.eye(4))
    for i in range(3):
        j,k=[a for a in range(3) if a!=i]
        e=lambda a:s.eye(3)[:,a]
        pair=lambda a,b:(e(a)+e(b))*(e(a)+e(b)).T+(e(a)-e(b))*(e(a)-e(b)).T
        zero((pair(i,j)+pair(i,k)-pair(j,k))/4-e(i)*e(i).T)
    for perm in permutations(range(3)):
        for signs in product((-1,1),repeat=3):
            R=s.zeros(3)
            for i,j in enumerate(perm):R[i,j]=signs[i]
            chi=s.prod(signs)
            for v in faces:
                w=R*v
                assert any(w==u or w==-u for u in faces)
                zero(vec(R*(v*v.T)*R.T)-vec(w*w.T))
            for v in corners:
                w=chi*R*v
                assert w in corners
                zero(s.diag(1,chi*R)*s.Matrix([1,*v])-s.Matrix([1,*w]))
    # Inversion fixes all projective lines but reverses true mixed slots.
    assert s.diag(1,-s.eye(3))!=s.eye(4)
    print('PASS actual 3+6+4 projective chart, determinants 16, all 48 B3 actions with twist')

if __name__=='__main__':
    trace_geometry();projective()
