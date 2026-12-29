"""Exact F8 Airy mixed-normal splitting, joint leading ranks, and tensor closure.
No full scalar/vector curved spectrum or physical admission.
"""
import argparse,json
from pathlib import Path
import sympy as S

IDS=[(i,j) for i in range(5) for j in range(i,5)]
E=S.diag(-1,1,1,1,1);I=S.I

def pack(p):return S.Matrix([p[i,j] for i,j in IDS])
def lift(c,p):return -c.T*p-p*c

def generators():
    c=S.zeros(5);c[0,4]=c[4,0]=1;L0=c
    c=S.zeros(5);c[0,3]=c[3,0]=1;L3=c
    c=S.zeros(5);c[3,4]=1;c[4,3]=-1;return L0,L3,c

def exact():
    t,B=S.symbols('t B',positive=True);a=S.Matrix(S.symbols('a:4'));p=S.zeros(5)
    for j in range(4):p[j,4]=p[4,j]=a[j]
    L0,L3,U3=generators()
    R=lambda p:3*I/t**2*p-2*I/B*lift(L0,p)-2*I/t**2*lift(L3,p)+2*I*B/t**2*lift(U3,p)
    M=S.Matrix([R(p)[j,4] for j in range(4)]).jacobian(a)*t**2/I
    assert M==S.Matrix([[3,0,0,2],[0,3,0,0],[0,0,3,0],[2,0,0,3]])
    assert M.eigenvals()=={1:1,3:2,5:1}
    q=S.Matrix([1,0,0,1,0]);harm=lambda h:-h[:,0]+h[:,3]-q*S.trace(E*h)/2
    # Normal derivative f'=1, f_zeta(0)=1/A at Dirichlet Airy zero.
    # Leading tangential harmonic after mixed Dirichlet closure.
    # Keep tangent/normal contributions; identity terms times mixed p have
    # no tangent contribution but may enter C_n through mixed trace rows.
    G=I*B*t**2/2*harm(R(p))+p[:,4]
    G=G.applyfunc(lambda x:S.factor(x.subs(B**2,1+t*t)))
    assert G[:4,0]==S.Matrix([t*t*(a[0]-a[3]),0,0,(1+t*t)*(a[0]-a[3])])
    # Principal Neumann Airy zero: vanishing material from normal Israel,
    # mixed metric zero, residual clock + harmonic + Gauss on remaining 11.
    h=S.Matrix(5,5,lambda i,j:S.Symbol('h%d%d'%(min(i,j),max(i,j))) if not (max(i,j)==4 and min(i,j)<4) else 0)
    H=harm(h);clock=(h[0,0]+S.trace(h[1:4,1:4]))/2-h[0,3]
    gauss=-h[0,0]-h[3,3]+2*h[0,3]
    assert S.expand(gauss-H[0]+H[3])==0
    assert S.expand(clock+H[0]+h[4,4]/2)==0
    cols=[h[i,j] for i,j in IDS if h[i,j]!=0];A=S.Matrix([*H[:4],clock,gauss]).jacobian(cols)
    assert A.rank()==5 and len(A.nullspace())==6
    # On the six-dimensional joint Neumann kernel, tangent projection of
    # the first connection correction is diagonal by helicity/null parity.
    # Normal-normal entry is zero; original clock stress has nonzero nn row.
    l,j=S.symbols('l j');P=S.zeros(5);P[0,0]=l;P[3,3]=j;P[0,3]=P[3,0]=(l+j)/2
    Q=R(P);assert Q[4,4]==0 and Q[1,1]==Q[2,2]==0
    N=S.Matrix([Q[0,0],Q[3,3]]).jacobian([l,j])*t*t/I
    assert N==S.Matrix([[5,2],[2,5]]) and N.eigenvals()=={3:1,7:1}
    for a0 in (1,2):
        P=S.zeros(5);P[0,a0]=P[a0,0]=P[3,a0]=P[a0,3]=1
        Q=R(P);assert Q[4,4]==0 and Q[:4,:4]==5*I/t**2*P[:4,:4]
    K=S.symbols('K',positive=True);stress=S.diag(-K*I/t,K*I/t,K*I/t,K*I/t)
    stress[0,3]=-K*I/t;stress[3,0]=K*I/t
    dn=2*E[:4,:4]*(-3*stress+S.trace(stress)*S.eye(4))
    assert S.trace(E[:4,:4]*dn)==4*K*I/t
    # Exact helicity-2 invariant operator, both independent tensor directions.
    h0,k0,kn=S.symbols('h k0 kn',real=True)
    gs=[]
    for j in range(1,4):
        c=S.zeros(5);c[0,j]=c[j,0]=h0;c[j,4]=-kn;c[4,j]=kn;gs.append(c)
    T1=S.diag(0,1,-1,0,0);T2=S.zeros(5);T2[1,2]=T2[2,1]=1
    for T in (T1,T2):
        assert all(lift(c,T)==S.zeros(5) for c in (L0,L3,U3))
        sq=sum((lift(c,lift(c,T)) for c in gs),S.zeros(5))
        assert (sq-2*(h0*h0-kn*kn)*T).applyfunc(S.expand)==S.zeros(5)
        assert S.trace(E*T)==0 and harm(T)==S.zeros(5,1)
        assert R(T)==3*I/t**2*T
        assert A*S.Matrix([T[i,j] for i,j in IDS if h[i,j]!=0])==S.zeros(A.rows,1)
    # Both tensor Israel rows: isotropic stress, commutator with diagonal K0
    # vanishes, scalar nn condition and skew vanish; Gauss exactly zero.
    beta=S.symbols('beta',positive=True);K0=S.diag(-1/beta,-beta,-beta,-beta)
    for T in (T1,T2):
        Ht=T[:4,:4];assert Ht*K0-K0*Ht==S.zeros(4) and S.trace(K0*E[:4,:4]*Ht)==0
    n=S.symbols('n',nonnegative=True);B=S.sqrt(1+t*t);aa=t*S.cosh(n)-B*S.sinh(n);cc=B*S.cosh(n)-t*S.sinh(n);N=cc/B
    assert S.simplify(cc*cc-aa*aa)==1
    assert S.simplify(S.diff(N,t)+S.sinh(n)/B**3)==0
    # Frozen scalar energy: Re[conj(z)(z² M + z D + Q)]
    r,s,m,d,q=S.symbols('r s m d q',real=True);z=r+I*s
    assert S.simplify(S.re(S.conjugate(z)*(z*z*m+z*d+q))-r*((r*r+s*s)*m+q)-(r*r+s*s)*d)==0
    return dict(exact_controls=11,mixed_correction_eigenvalues=[1,3,3,5],neumann_joint_leading_rank=5,neumann_joint_leading_kernel=6,tensor_physical_directions=2,neumann_joint_correction_eigenvalues=[3,3,3,5,5,7],neumann_shift_limits=["-3/(2t)","-5/(2t)","-7/(2t)"],dirichlet_shift_limits=['-1/(2t)','-3/(2t)','-3/(2t)','-5/(2t)'],tensor_potential_cancels=True,full_scalar_vector_admission=False,physical_admission=False)

def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args();out=exact();a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
