#!/usr/bin/env python3
"""Exact D4 directional frame for the original YM metric marks, not a measure.
Consumes the committed metric_contact.json. Retains all cross contacts.
"""
import argparse, json, hashlib
from itertools import combinations, combinations_with_replacement, product, permutations
from pathlib import Path
import sympy as S


def run(path, output):
    raw=Path(path).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='517be5412dcd6af788595e1e45d7a4d1dc86094bb7d300b4f483aaf8ccc32592'
    data=json.loads(raw); metrics=list(combinations_with_replacement(range(4),2)); n=10
    Q=S.Rational; I=S.eye(n); eye=S.eye(4); basis=[]
    for i,j in metrics:
        m=S.zeros(4);m[i,j]=1;m[j,i]=1;basis.append(m)
    def vec(A):return S.Matrix([A[i,j] for i,j in metrics])
    def mat(v):return sum((x*m for x,m in zip(v,basis)),S.zeros(4))
    W=S.diag(*[1 if i==j else 2 for i,j in metrics]); t=vec(eye)
    J=t*t.T/4; D=S.diag(*[int(i==j) for i,j in metrics]); P3=D-J; P6=I-D
    labels=[(i,j,s) for i,j in combinations(range(4),2) for s in (1,-1)]
    roots=[eye[:,i]+s*eye[:,j] for i,j,s in labels]
    E=S.Matrix([[((v.T*m*v)[0]/2) for m in basis] for v in roots])
    L=(I-Q(1,2)*t*t.T/3)*W.inv()*E.T  # inverse frame operator: I - tt^T/6
    checks=0
    assert E.rank()==10 and L*E==I;checks+=2
    assert E.T*E==W+t*t.T/2;checks+=1
    assert (E*L)**2==E*L and E*L==(E*L).T;checks+=2
    assert E*J*L==S.ones(12)/12;checks+=1
    assert E*P3*L+E*P6*L==E*L-S.ones(12)/12;checks+=1
    assert sum((v*v.T/2 for v in roots),S.zeros(4))==3*eye;checks+=1
    # Fourth moment and all real symmetric tensors, rational dyads.
    for i,j,k,l in product(range(4),repeat=4):
        expected=Q(int(i==j and k==l)+int(i==k and j==l)+int(i==l and j==k),2)
        assert sum(v[i]*v[j]*v[k]*v[l]/4 for v in roots)==expected;checks+=1
    # All actual signed permutations act by permutations of the 12 lines.
    for p in permutations(range(4)):
        for signs in product((-1,1),repeat=4):
            R=S.zeros(4)
            for i in range(4):R[p[i],i]=signs[i]
            A=S.Matrix.hstack(*(vec(R*m*R.T) for m in basis))
            assert A.T*W*A==W;checks+=1
            assert A*P3==P3*A and A*P6==P6*A;checks+=2
            EA=E*A
            assert sorted(map(tuple,EA.tolist()))==sorted(map(tuple,E.tolist()));checks+=1
    # The existing nonlattice physical rotation in the (ct,x1) plane.
    R=eye.copy();R[:2,:2]=S.Matrix([[3,-4],[4,3]])/5
    A=S.Matrix.hstack(*(vec(R*m*R.T) for m in basis)); U=E*A*L
    assert A.T*W*A==W and U.T*U==E*L and U*E==E*A;checks+=3
    z3,z6=S.symbols('z3 z6'); Z=z3*P3+z6*P6
    v=vec(S.diag(1,-1,0,0)); b=vec(basis[metrics.index((0,1))])
    assert A*v==-Q(7,25)*v+Q(24,25)*b;checks+=1
    assert A*b==-Q(24,25)*v-Q(7,25)*b;checks+=1
    assert (A*Z-Z*A)*v==Q(24,25)*(z3-z6)*b;checks+=1
    # Five planar antipodal classes: centre, two axes, two diagonals.
    for i,j in combinations(range(4),2):
        T=eye[:,i]*eye[:,i].T+2*(eye[:,i]*eye[:,j].T+eye[:,j]*eye[:,i].T)+3*eye[:,j]*eye[:,j].T
        a,b0=eye[:,i],eye[:,j]; dirs=[S.zeros(4,1),a,b0,a+b0,a-b0]
        vals=[(v.T*T*v)[0] for v in dirs];assert vals[0]==0 and vals[3]+vals[4]==2*(vals[1]+vals[2]);checks+=2
        for v,x in zip(dirs,vals):assert ((-v).T*T*(-v))[0]==x;checks+=1
    # Rechart actual full energy+metric mixed Gram, subtraction and removed contact.
    def qmat(key):return S.Matrix([[Q(x) for x in row] for row in data[key]])
    B=qmat('mixed_gram'); X=qmat('subtraction'); K=qmat('removed_gram')
    E11=S.diag(S.ones(1,1),E);L11=S.diag(S.ones(1,1),L)
    Bf=B*E11.T; Xf=X*E11.T; Kf=E11*K*E11.T
    assert Bf.rank()==B.rank()==10;checks+=1
    assert Bf*L11.T==B and Xf*L11.T==X and L11*Kf*L11.T==K;checks+=3
    assert Kf==Bf.T*Xf;checks+=1
    assert Kf*S.Matrix([0]+[1]*12)==S.zeros(13,1);checks+=1
    assert Kf.rank()==10;checks+=1
    # Directional complement is pure redundancy, not physical null states.
    assert (S.eye(12)-E*L).rank()==2;checks+=1
    result={'scope':'Exact physical tensor readout and actual fixed-depth contact rechart; no interacting rotation or physical gap.', 'input_sha256':hashlib.sha256(raw).hexdigest(),'checks':checks,'frame_rank':E.rank(),'redundancy_rank':2,'direction_labels':[list(x) for x in labels],'frame':[[str(x) for x in r] for r in E.tolist()],'left_inverse':[[str(x) for x in r] for r in L.tolist()],'rotation_on_frame':[[str(x) for x in r] for r in U.tolist()],'mixed_contact_rank':Bf.rank(),'removed_contact_rank':Kf.rank(),'metric_trace_frame_null':True}
    Path(output).write_text(json.dumps(result,indent=2)+'\n');print(checks,'exact assertions PASS; mixed contact rank',Bf.rank())


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('output');a=p.parse_args();run(a.input,a.output)
