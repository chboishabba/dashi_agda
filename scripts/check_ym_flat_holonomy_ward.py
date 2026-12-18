#!/usr/bin/env python3
"""Actual first-shell flat Cartan holonomy and direct trace at all sign nodes.
Exact rational Laurent rows, not a certificate of the full p^2 loop integral.
"""
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
from math import lcm
from pathlib import Path
import argparse,json,os
import numpy as np
import sympy as S
from check_ym_mixed_wave_generated import Lift
from check_ym_lifted_directed_strip import rows

def dm(x):
    d=lcm(*(int(v.q) for v in x));return np.array([int(v*d) for v in x],dtype=object).reshape(x.shape),d

def matmul(x,y):
    a,d=dm(x);b,e=dm(y);return S.Matrix((a@b).tolist())/(d*e)

def jets(r,n,flags,axis):
    out=[defaultdict(Q) for _ in range(3)]
    for i,row in enumerate(r):
        for (j,d),c in row.items():
            c*=(-1)**(sum(a*b for a,b in zip(flags,d))%2);v=int(d[axis])
            for l in range(3):out[l][i,j]+=c*Q(v**l,2 if l==2 else 1)
    return [S.SparseMatrix(len(r),n,{k:S.Rational(int(v.numerator),int(v.denominator)) for k,v in a.items() if v}) for a in out]

def mul(a,b):return [sum((matmul(a[i],b[j-i]) for i in range(j+1)),S.zeros(a[0].rows,b[0].cols)) for j in range(3)]
def sharp(a):return [(-1)**j*x.T for j,x in enumerate(a)]
def trprod(a,b):
    assert a.rows==b.cols and a.cols==b.rows
    return sum(a[i,j]*b[j,i] for i in range(a.rows) for j in range(a.cols))

def run(checkpoint):
    _,_,A,B=rows(Lift(1));zero=(0,)*4;ae=jets(A,45,zero,0);be=jets(B,4,zero,0);H=mul(sharp(ae),ae);G0=H[0].inv(method='DM');Bmix=mul(sharp(ae),be);q=S.eye(4)[:,1];v0=-matmul(G0,Bmix[0])*q;v1=-matmul(G0,(Bmix[1]*q+H[1]*v0));y0=ae[0]*v0+be[0]*q;y1=ae[0]*v1+ae[1]*v0+be[1]*q
    assert y0==S.zeros(96,1);assert sum(x*x for x in y1)==1
    # Face weights are actual external saddle curvature derivatives.
    weights=[x*x for x in y1]
    out=[]
    if checkpoint.exists():out=json.loads(checkpoint.read_text())
    done={tuple(r['node']) for r in out};assert len(done)==len(out)
    for k in product((0,1),repeat=4):
        if k in done:continue
        a=jets(A,45,k,1);h=mul(sharp(a),a);g=h[0].inv(method='DM');assert matmul(h[0],g)==S.eye(45)
        gh1=matmul(g,h[1]);gh2=matmul(g,h[2]);
        # t=i*k_1, so physical second derivative of logdet is -2*[t^2].
        # SU2 two adjoint charge modes +/-2 times 1/2 logdet yields 2*second derivative.
        hol=-4*(S.trace(gh2)-trprod(gh1,gh1)/2)
        ag=matmul(a[0],g);sigma=[sum(ag[i,j]*a[0][i,j] for j in range(45)) for i in range(96)]
        assert sum(sigma)==45 and all(0<=x<=1 for x in sigma)
        d=sum(w*s for w,s in zip(weights,sigma));rep=-Q(10,24)*Q(d)
        r={'node':list(k),'holonomy':str(hol),'curvature_weight':str(d),'direct':str(rep)};out.append(r)
        tmp=checkpoint.with_suffix('.tmp');tmp.write_text(json.dumps(out,indent=2)+'\n');os.replace(tmp,checkpoint)
        print('WARD',k,r,flush=True)
    assert len(out)==16
    for k,expected in [((0,0,0,0),Q(-11,24)),((0,0,0,1),Q(31,210)),((1,0,0,0),Q(31,210))]:
        got=Q(next(r['holonomy'] for r in out if tuple(r['node'])==k));assert got==expected,(k,got,expected)
    print('COMPLETE',json.dumps({key:str(sum(Q(r[key]) for r in out)/16) for key in ('holonomy','curvature_weight','direct')}),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--checkpoint',type=Path,required=True);a=ap.parse_args();run(a.checkpoint)
