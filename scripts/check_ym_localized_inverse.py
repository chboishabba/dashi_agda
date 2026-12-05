#!/usr/bin/env python3
"""Exact localized inverse residual of actual first-shell Laurent Gram.
Floating FFT only proposes P. Integer convolution certifies all k, not a grid.
BLAS products are exact binary64 integers under an explicit absolute-sum guard.
"""
import argparse,json,hashlib
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from math import lcm,isqrt
import numpy as np
Z=(0,)*4

def matrix(m,d):
    vals=[Q(x)*d for row in m for x in row];assert all(x.denominator==1 for x in vals)
    return np.array([int(x) for x in vals],dtype=np.int64).reshape(len(m),len(m[0]))
def maxabs(m):return max(abs(int(m.min())),abs(int(m.max())))
def schur(m):return max(int(np.abs(m).sum(axis=0).max()),int(np.abs(m).sum(axis=1).max()))
def sqrtup(x,d=10**10):
    v=(x.numerator*d*d+x.denominator-1)//x.denominator; a=isqrt(v);return Q(a+(a*a<v),d)
def run(path,output,grid=8,radius=3,bits=24):
    raw=Path(path).read_bytes();data=json.loads(raw);hden=lcm(*(Q(v).denominator for k,m in data['H'] for row in m for v in row));H={tuple(k[1:]):matrix(m,hden) for k,m in data['H']};assert all(k[0]==0 for k,m in data['H']);n=next(iter(H.values())).shape[0]
    assert all(abs(k[0])<=1 for k in H)
    assert 2*radius<grid
    a=np.zeros((grid,)*4+(n,n));
    for k,m in H.items():a[tuple(x%grid for x in k)]+=m/hden
    h=np.fft.fftn(a,axes=(0,1,2,3));del a
    # fft uses exp(-ik.d); ifft gives coefficients for that convention.
    v=np.fft.ifftn(np.linalg.inv(h),axes=(0,1,2,3));del h
    d=1<<bits;P={k:np.rint(d*v[tuple(x%grid for x in k)].real).astype(np.int64) for k in product(range(-radius,radius+1),repeat=4)};del v
    # Enforce exact Laurent Hermiticity, irrespective of floating roundoff.
    for k in P:
        l=tuple(-x for x in k)
        if k<l:P[l]=P[k].T.copy()
        elif k==l:P[k]=np.triu(P[k])+np.triu(P[k],1).T
    assert all(np.array_equal(v,P[tuple(-x for x in k)].T) for k,v in P.items())
    hpmax=max(maxabs(m) for m in H.values());ppmax=max(maxabs(m) for m in P.values());dd=hden*d
    # Each binary64 dot product is an exact integer if even its absolute
    # sum is <=2^53. Each coefficient sums at most |H| such products.
    dot=n*hpmax*ppmax;assert dot<2**53
    assert len(H)*dot*2+dd<2**62
    assert 2*n*(len(H)*dot+dd)<2**63
    Pf={k:v.astype(np.float64) for k,v in P.items()}
    accum=[{}, {}, {}]
    for k,m in H.items():
        mf=m.astype(np.float64)
        for l,w in Pf.items():
            key=tuple(x+y for x,y in zip(k,l));prod=(mf@w).astype(np.int64)
            for j in range(3):
                coeff=k[0]**j
                if not coeff:continue
                a=accum[j]
                if key in a:a[key]+=coeff*prod
                else:a[key]=coeff*prod
    del Pf
    # R=I-HP; physical shift derivatives R_j carry i^j and 1/j!.
    R=accum[0];R[Z]-=dd*np.eye(n,dtype=np.int64)
    eps=Q(sum(schur(m) for m in R.values()),dd)
    assert eps<1, f'no uniform contraction certificate: {float(eps)}'
    # derivative of H(k) times P(k), not derivative of whole HP.
    a1=Q(sum(schur(m) for m in accum[1].values()),dd)/(1-eps)
    a2=Q(sum(schur(m) for m in accum[2].values()),2*dd)/(1-eps)
    pcap=Q(sum(schur(m) for m in P.values()),d)
    gcap=pcap/(1-eps)
    # R Taylor derivatives arise by shifting the whole Laurent symbol.
    rcap=[Q(sum(abs(k[0])**j*schur(m) for k,m in R.items()),dd*(2 if j==2 else 1)) for j in range(3)]
    # Python integer scalar squares, no int64 overflow.
    rsq=[Q(sum((k[0]**(2*j))*sum(int(x)*int(x) for x in m.ravel()) for k,m in R.items()),dd**2*(4 if j==2 else 1)) for j in range(3)]
    out={'checkpoint_sha256':hashlib.sha256(raw).hexdigest(),'grid_proposal':grid,'radius':radius,'denominator':d,'H_denominator':hden,'P_blocks':len(P),'residual_blocks':len(R),'exact_dot_abs_bound':dot,'uniform_residual_cap':str(eps),'residual_shift_caps':list(map(str,rcap)),'residual_shift_L2_squared':list(map(str,rsq)),'inverse_cap':str(gcap),'relative_H1_cap':str(a1),'relative_H2_cap':str(a2),'scope':'Exact coefficientwise whole-torus certificate of actual first-shell H only. FFT is proposal, no floating certification. No signed loop sign.'}
    Path(output).write_text(json.dumps(out,indent=2)+'\n')
    for k in ('uniform_residual_cap','inverse_cap','relative_H1_cap','relative_H2_cap'):print(k,float(Q(out[k])),out[k],flush=True)
    print('residual L2 squared',*[float(x) for x in rsq],flush=True)
    # Store rational P as a compact reproducible local artifact (not required to certify receipt alone).
    np.savez_compressed(str(Path(output).with_suffix('.npz')),keys=np.array(list(P)),numerators=np.stack(list(P.values())),denominator=d)
    print('PASS exact whole-torus localized inverse certificate',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('checkpoint');p.add_argument('output');p.add_argument('--grid',type=int,default=8);p.add_argument('--radius',type=int,default=3);p.add_argument('--bits',type=int,default=24);a=p.parse_args();run(a.checkpoint,a.output,a.grid,a.radius,a.bits)
