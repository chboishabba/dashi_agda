"""W97 outer harmonic-preserving null-frame split, exact principal controls.
The original comparison closures remain unchanged. No coupled IBVP admission.
"""
import argparse,json
from pathlib import Path
import sympy as S


def exact():
    # Physical frame order 0,1,2,3,n. Null frame order L,1,2,3,U.
    E=S.diag(-1,1,1,1,1);I=S.eye(5)
    V=S.Matrix.hstack(I[:,0]+I[:,4],I[:,1],I[:,2],I[:,3],I[:,0]-I[:,4])
    P=S.Matrix(5,5,lambda i,j:S.Symbol('p%d%d'%(min(i,j),max(i,j))))
    tr=lambda p:p-E*S.trace(E*p)/2
    ids=[(i,j) for i in range(5) for j in range(i,5)]
    # Coefficient of normal derivative in C, all other jets held fixed.
    B=tr(P);C=B[4,:].T;Q=V.T*B*V
    rows=S.Matrix([Q[i,j] for i in range(4) for j in range(i,4)]+list(V.T*C))
    M=rows.jacobian([P[i,j] for i,j in ids]);assert M.det()!=0
    # Exact null-frame divergence for arbitrary five independent derivatives.
    D=[S.Matrix(5,5,lambda i,j:S.Symbol('d%d_%d%d'%(a,min(i,j),max(i,j)))) for a in range(5)]
    F=[V.T*x*V for x in D];G=V.T*S.Matrix([sum(E[a,a]*D[a][a,b] for a in range(5)) for b in range(5)])
    DL=F[0]+F[4];DU=F[0]-F[4]
    expect=S.Matrix([- (DL[4,b]+DU[0,b])/2+sum(F[a][a,b] for a in range(1,4)) for b in range(5)])
    assert (G-expect).applyfunc(S.expand)==S.zeros(5,1)
    # On normalized decaying principal modes the ten free rows and five
    # harmonic equations are triangular, independently of frequency.
    q=S.Matrix(5,5,lambda i,j:S.Symbol('q%d%d'%(min(i,j),max(i,j))))
    r,h1,h2,h3=S.symbols('r h1 h2 h3');h=[h1,h2,h3]
    free=[q[i,j] for i in range(4) for j in range(i,4)]
    unknown=[q[0,4],q[1,4],q[2,4],q[3,4],q[4,4]]
    harm=[q[4,b]+r*q[0,b]-2*sum(h[a-1]*q[a,b] for a in range(1,4)) for b in range(5)]
    J=S.Matrix(free+harm).jacobian(free+unknown);assert J.det()==1
    # Old all-component outgoing condition does not imply C=0 for general jets.
    A=S.zeros(5);A[0,0]=1
    old=tr(A);oldC=S.Matrix([-(old[0,b]+old[4,b]) for b in range(5)])
    assert oldC!=S.zeros(5,1) # p_t=A, p_n=-A, tangential jets zero
    # Wall Robin lifting and trace-correction constants, d=1/8 and b<=2.
    d=S.Rational(1,8);b=S.Integer(2);lam=4*b/d;n=S.symbols('n');chi=n*(1-n/d)
    assert chi.subs(n,0)==chi.subs(n,d)==0 and S.diff(chi,n).subs(n,0)==1
    assert b*d<=S.Rational(1,4) and b/d<=lam/4
    return dict(normal_derivative_determinant=str(M.det()),normalized_principal_determinant=str(J.det()),old_outgoing_constraint=list(map(str,oldC)),trace_length=str(d),robin_norm_bound=str(b),mass_shift=str(lam),exact_controls=5)


def owner_matrix(t,k,n):
    """Actual original divtrace rows, plus ten free trace-reversed outgoing rows.
    Unknown is pack(p_n). A prescribed total C=0 includes quadratic gauge.
    No numerical derivative and no replacement for original owner.
    """
    import numpy as np
    import check_f8_original_retarded_all_sector as owner
    E=owner.E;V=np.eye(5);V[:,0]=np.array([1,0,0,0,1]);V[:,4]=np.array([1,0,0,0,-1])
    ids=[(i,j) for i in range(4) for j in range(i,4)]
    def free(p):
        q=V.T@(p-E*np.trace(E@p)/2)@V
        return np.array([q[i,j] for i,j in ids])
    zero=np.zeros((5,5),complex)
    M=np.column_stack([np.r_[free(owner.unpack(v)),V.T@owner.divtrace(t,k,n,zero,zero,owner.unpack(v))] for v in np.eye(15)])
    def boundary(p,pt,gauge,free_data):
        N=owner.geo(t,n)[2]
        rhs=np.r_[free_data-free(pt/N),-V.T@(owner.divtrace(t,k,n,p,pt,zero)+gauge)]
        pn=owner.unpack(np.linalg.solve(M,rhs))
        np.testing.assert_allclose(free(pt/N+pn),free_data,atol=1e-11,rtol=1e-11)
        np.testing.assert_allclose(owner.divtrace(t,k,n,p,pt,pn)+gauge,0,atol=1e-11)
        return pn
    return M,boundary


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--owner',action='store_true');a=p.parse_args()
    out=exact();out['owner_replay']=False
    if a.owner:
        import numpy as np
        import check_f8_original_retarded_all_sector as owner
        owner.pins();rng=np.random.default_rng(97);rows=[]
        for t,k in [(1.,0.),(1.,32.),(1.05,128.)]:
            M,bc=owner_matrix(t,k,.125);p=owner.unpack(rng.normal(size=15)+1j*rng.normal(size=15));pt=owner.unpack(rng.normal(size=15));g=rng.normal(size=5);f=rng.normal(size=10);bc(p,pt,g,f);rows.append(float(np.linalg.det(M).real))
        out.update(owner_replay=True,owner_determinants=rows)
    out.update(coupled_evolution=False,physical_admission=False)
    a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
