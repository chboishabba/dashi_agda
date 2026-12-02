"""Small exact 64-state two-cell regression of real enclosure/tangency constructors.
Synthetic geometry is only an implementation control, NOT physical admission.
"""
import sympy as S
from solar_steelman_history_matrix_enclosure import construct

def check():
    n=2;ne=15;nb=1;nz=2
    C=S.zeros(nb,ne);C[0,0]=1
    B=S.zeros(ne,nz);B[0,0]=1;B[1,1]=1
    m={'d':{'M':S.eye(ne),'N':S.eye(nb),'C':C,'T':S.eye(15)},
       'B':B,'H':S.eye(nz)}
    c={k:S.Integer(0) for k in range(-4,5)};c[0]=3
    zz=lambda:S.zeros(1,1)
    force={w:(zz(),zz()) for w in (1,2)}
    a={'models':[([i],force,c) for i in range(n)],
       'rows':[{'X':S.zeros(15)},{'X':S.zeros(15),'load':S.Integer(1)}],
       'parent':{1:0},'order':[0,1],'flows':{1:S.Integer(2)},
       'data':{w:[(S.zeros(nz,1),S.zeros(nz,1))] for w in (1,2)}}
    enclosed=construct(m,a,0,S.Rational(1,100),degree=4)
    assert [P.shape for P,e in enclosed]==[(64,64),(64,2),(64,2),(2,64)]
    assert all(e>=0 and not any(v.has(S.Float) for v in P) for P,e in enclosed)
    from solar_steelman_history_acceptance import leaf,exact_tangency,endpoint_ratio
    Q,L=leaf(m,a)
    assert L*Q==S.eye(Q.cols)
    assert exact_tangency(m,a,Q,L)
    R=endpoint_ratio(m,a)
    assert R.shape==(2,64)
    print('PASS exact synthetic 64-state two-cell assembly and three structural tangencies')
if __name__=='__main__':check()
