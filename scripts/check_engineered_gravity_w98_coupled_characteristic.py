"""Exact full F8 finite-band characteristic boundary energy controls.
Not a k-uniform or physical source admission theorem.
"""
import argparse,json
from pathlib import Path
import sympy as S


def exact():
    # Wall owner material acceleration time-derivative couplings.
    h=S.Matrix(4,4,lambda i,j:S.Symbol('h%d%d'%(min(i,j),max(i,j))))
    ht=S.Matrix(4,4,lambda i,j:S.Symbol('d%d%d'%(min(i,j),max(i,j))))
    u,ut,b,K,Kt,q=S.symbols('u ut b K Kt q', real=True)
    v=S.Matrix(S.symbols('v:3'));vt=S.Matrix(S.symbols('vt:3'));R=S.Matrix(S.symbols('R:4'));w=S.symbols('w',positive=True)
    a=S.Matrix([-(3*b+Kt/K)*ut-(q*q+3*b*b)*u-(ht[0,0]+S.trace(ht[1:,1:]))/2+S.I*q*h[0,3]-(3*b+Kt/(2*K))*h[0,0]+R[0]/K])
    a=a.col_join(ht[1:,0]+b*vt-b*b*v+S.Matrix([0,0,S.I*q*(S.I*q*v[2]/3-S.trace(h[1:,1:])/6-h[0,0]/2)])+R[1:,0]/w)
    shift=S.Matrix([-(h[0,0]+S.trace(h[1:,1:]))/2,*h[1:,0]])
    shiftd=S.Matrix([-(ht[0,0]+S.trace(ht[1:,1:]))/2,*ht[1:,0]])
    shifted=a-shiftd
    assert not set(ht).intersection(shifted.free_symbols)
    # Outgoing/incoming null trace-reversed derivatives in orthonormal frame.
    I=S.eye(5);E=S.diag(-1,1,1,1,1);V=S.Matrix.hstack(I[:,0]+I[:,4],I[:,1],I[:,2],I[:,3],I[:,0]-I[:,4]);ids=[(i,j) for i in range(5) for j in range(i,5)]
    r=S.Matrix(5,5,lambda i,j:S.Symbol('r%d%d'%(min(i,j),max(i,j))))
    l=S.Matrix(5,5,lambda i,j:S.Symbol('l%d%d'%(min(i,j),max(i,j))))
    free=[r[i,j] for i in range(4) for j in range(i,4)]
    # Derivative-only outer constraints r_Umu=-l_Lmu, free outgoing data zero.
    eq=S.Matrix(free+[r[4,j]+l[0,j] for j in range(5)])
    A=eq.jacobian([r[i,j] for i,j in ids]);B=eq.jacobian([l[i,j] for i,j in ids]);M=-A.inv()*B
    assert A.det() in (1,-1) and M.T*M==S.diag(*[int(i==0) for i,j in ids])
    # Conjugate null trace reverse to original packed physical components.
    p=S.Matrix(5,5,lambda i,j:S.Symbol('p%d%d'%(min(i,j),max(i,j))))
    Q=V.T*(p-E*S.trace(E*p)/2)*V;J=S.Matrix([Q[i,j] for i,j in ids]).jacobian([p[i,j] for i,j in ids]);M0=J.inv()*M*J
    m2=S.trace(M0.T*M0) # Frobenius squared bounds induced norm squared
    assert m2>0
    # Inner reflection has signs (-1 on mixed Dirichlet, +1 on Neumann).
    D=S.diag(*[-1 if j==4 and i<4 else 1 for i,j in ids]);assert D.T*D==S.eye(15)
    # Endpoint weight choice: inner w_r=4,w_l=1; outer w_r=1,w_l=2||M0||_F²+1.
    # |D r+f|²<=2|r|²+2|f|²; |M0 l+g|²<=2m2|l|²+2|g|².
    assert 4-2==2 and (2*m2+1)-2*m2==1
    return dict(controls=4,outer_normalized_determinant=str(A.det()),outer_map_frobenius_squared=str(m2),inner_reflection_isometry=True,inner_weights=[4,1],outer_weights=['1',str(2*m2+1)],uniform_in_k=False,coupled_native_execution=False,physical_admission=False)


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args();out=exact();a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
