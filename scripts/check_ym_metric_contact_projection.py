#!/usr/bin/env python3
"""Exact first-shell mixed energy-innovation / actual rooted metric Gram.
Uses the existing lifted curl rows; not a continuous Wilson integration.
All entries are per Lie-algebra dimension in the source's trace metric.
"""
from check_ym_cross_color_contact import actual_rows, actual_gram, Z, axes
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement
from collections import defaultdict
from pathlib import Path
import argparse,json,hashlib
import sympy as S

planes=list(combinations(axes,2))
metrics=list(combinations_with_replacement(axes,2))

def corner(x,i,j,s,t):
    return tuple(a+s*(k==i)+t*(k==j) for k,a in enumerate(x))

def marks(v,x):
    # Exact leading quadratic form of YMClayTerminalMetricSourceHalfCylinder §1:
    # diagonals are the mean of the four squared plaquette curvatures / 2;
    # off-diagonal Gamma uses the two signed clover means / 2.
    E={};C={}
    for i,j in planes:
        a=[v.get((corner(x,i,j,s,t),i,j),0) for s,t in product((-1,0),repeat=2)]
        E[i,j]=Q(sum(y*y for y in a),8)
        C[i,j]=Q(sum(a),4);C[j,i]=-C[i,j]
    total=sum(E.values())
    def gamma(i,k,j,l):
        if i==k or j==l:return Q(0)
        if {i,k}=={j,l}:
            return E[tuple(sorted((i,k)))]*(1 if (i<k)==(j<l) else -1)
        return C[i,k]*C[j,l]/2
    T=[(total/2 if i==j else 0)-sum(gamma(i,k,j,k) for k in axes) for i,j in metrics]
    assert sum(T[m] for m,(i,j) in enumerate(metrics) if i==j)==0
    return [total]+T

def run(output,checkpoint=None):
    rows=actual_rows();H=actual_gram();n=45;checks=0
    assert len(H)==13793 and len({k for i,j,k in H})==33;checks+=2
    if checkpoint:
        raw=Path(checkpoint).read_bytes()
        assert hashlib.sha256(raw).hexdigest()=="bfd4e182f2b923b9b371454cea36f0b988ddffff8e038eac0f0807136bc36eb3"
        old={(i,j,tuple(k[1:])):Q(x) for k,m in json.loads(raw)["H"] for i,row in enumerate(m) for j,x in enumerate(row) if Q(x)}
        assert H==old;checks+=len(H)+1
    V=[{} for _ in range(n)]
    for (x,(i,j)),a in zip(product(product(range(2),repeat=4),planes),rows):
        for (r,d),v in a.items():
            y=tuple(a-2*b for a,b in zip(x,d))
            assert (y,i,j) not in V[r]
            V[r][y,i,j]=v;checks+=1
    M=S.zeros(n);B=S.zeros(n,11);local=[]
    for (i,j,d),v in H.items():M[i,j]+=S.Rational(v*v/(2*H[i,i,Z]*H[j,j,Z]))
    for r,v in enumerate(V):
        norm=sum(y*y for y in v.values())
        assert Q(norm,256)==H[r,r,Z];checks+=1
        roots={corner(x,i,j,s,t) for x,i,j in v for s,t in product((0,1),repeat=2)}
        coeff=[Q(0)]*11
        for x in sorted(roots):
            z=[a/norm for a in marks(v,x)]
            for k,a in enumerate(z):coeff[k]+=a
            if any(z):local.append([r,list(x),list(map(str,z))])
        assert coeff[0]==Q(1,2);checks+=1
        assert sum(coeff[k+1] for k,(i,j) in enumerate(metrics) if i==j)==0;checks+=1
        B[r,:]=S.Matrix(1,11,coeff)
    assert M==M.T;checks+=1
    assert sum(M)==S.Rational(12827003,392040);checks+=1
    # Exact positive LDL on the previously derived actual overlap Gram.
    L,D=M.LDLdecomposition(hermitian=False)
    assert all(D[i,i]>0 for i in range(n));checks+=n
    assert L*D*L.T==M;checks+=1
    X=M.inv(method='DM')*B
    assert M*X==B;checks+=n*11
    removed=B.T*X
    assert removed==removed.T;checks+=1
    trace=S.Matrix([0]+[int(i==j) for i,j in metrics]);assert B*trace==S.zeros(n,1);checks+=n
    assert X*trace==S.zeros(n,1);checks+=n
    assert removed*trace==S.zeros(11,1);checks+=11
    assert B.rank()==10;checks+=1
    result={'scope':'Leading fixed-first-shell mixed contact Gram, per Lie dimension. Not the renormalized physical stress.',
            'columns':['energy']+[f'T{i}{j}' for i,j in metrics], 'checks':checks,
            'contact_rank':n,'mixed_rank':B.rank(),'local_rows':len(local),
            'mixed_gram':[[str(x) for x in row] for row in B.tolist()],
            'subtraction':[[str(x) for x in row] for row in X.tolist()],
            'removed_gram':[[str(x) for x in row] for row in removed.tolist()],
            'local_mixed_rows':local}
    Path(output).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('actual mixed rank',result['mixed_rank'],'local rows',len(local),'checks',checks,flush=True)
    print('removed diagonal', [float(removed[i,i]) for i in range(11)],flush=True)
    print('energy removed exact',removed[0,0],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output');p.add_argument('--checkpoint');a=p.parse_args();run(a.output,a.checkpoint)
