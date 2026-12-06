#!/usr/bin/env python3
"""Exact dyadic SU(2) constrained Hessian Bloch symbol and inverse certificates.
Integer Laurent algebra is the certificate input; NumPy is only a comparator.
No CI, no continuum coefficient-sign or interacting remainder claim.
"""
from collections import defaultdict
from itertools import product
from fractions import Fraction
import numpy as np

AXES=range(4)
OFFSETS=list(product((0,1),repeat=4))
FACES=[(i,j) for i in AXES for j in AXES if i<j]
def step(x,i):
    z=list(x);z[i]+=1;return tuple(z)
def label(x,i):
    return (tuple(v//2 for v in x),tuple(v%2 for v in x),i)
def is_tree(p,i):
    return p[i]==0 and all(p[j]==0 for j in range(i+1,4))
def is_selected(p,i):
    return p[i]==1 and all(p[j]==0 for j in AXES if j!=i)
FREE=[(p,i) for p in OFFSETS for i in AXES if
      not is_tree(p,i) and not is_selected(p,i)]
SELECTED=[(p,i) for p in OFFSETS for i in AXES if is_selected(p,i)]
FIDS={k:i for i,k in enumerate(FREE)}
SIDS={k:i for i,k in enumerate(SELECTED)}
assert len(FREE)==45 and len(SELECTED)==4

def face_row(p,i,j,ids):
    out=defaultdict(int)
    for x,axis,sgn in ((p,i,1),(step(p,i),j,1),
                       (step(p,j),i,-1),(p,j,-1)):
        root,parity,direction=label(x,axis)
        if (parity,direction) in ids:
            out[(ids[parity,direction],root)]+=sgn
    return {k:v for k,v in out.items() if v}
RF=[face_row(p,i,j,FIDS) for p in OFFSETS for i,j in FACES]
RS=[face_row(p,i,j,SIDS) for p in OFFSETS for i,j in FACES]
assert len(RF)==len(RS)==96

def coefficient_symbol(rows_a,rows_b):
    out=defaultdict(int)
    for arow,brow in zip(rows_a,rows_b):
        for (a,ra),va in arow.items():
            for (b,rb),vb in brow.items():
                d=tuple(y-x for x,y in zip(ra,rb))
                out[(a,b,d)]+=va*vb
    return {k:v for k,v in out.items() if v}
HCOEF=coefficient_symbol(RF,RF)
BCOEF=coefficient_symbol(RF,RS)
CCOEF=coefficient_symbol(RS,RS)

def bloch(phase,coefficients,rows,cols):
    out=np.zeros((rows,cols),dtype=complex)
    for (i,j,shift),v in coefficients.items():
        out[i,j]+=v*np.exp(1j*np.dot(phase,shift))
    return out
def H(phase):
    h=bloch(phase,HCOEF,45,45)
    assert np.max(np.abs(h-h.conj().T))<1e-10
    return h
def B(phase):
    return bloch(phase,BCOEF,45,4)
def C(phase):
    return bloch(phase,CCOEF,4,4)
def schur(phase):
    h=H(phase);b=B(phase)
    return C(phase)-b.conj().T@np.linalg.solve(h,b)
def gradient(phase):
    # Selected links are indexed by parity-bit lexicographic order,
    # NOT Cartesian axis order. Preserve actual (offset,axis) indices.
    return np.array([np.expm1(1j*phase[axis]) for _,axis in SELECTED])


def real_action(x,M,cols=RF):
    result=np.zeros((M,)*4+(45,))
    for root in product(range(M),repeat=4):
        for free,source in zip(RF,cols):
            z=0.
            for (b,shift),v in source.items():
                site=tuple((root[k]+shift[k])%M for k in AXES)
                z+=v*x[site+(b,)]
            for (a,shift),v in free.items():
                site=tuple((root[k]+shift[k])%M for k in AXES)
                result[site+(a,)]+=v*z
    return result

def fourier_action(x,M,coefficients,cols):
    y=np.zeros((M,)*4+(45,),dtype=complex)
    coeff=np.fft.fftn(x,axes=(0,1,2,3))
    for wave in product(range(M),repeat=4):
        phase=np.array([2*np.pi*k/M for k in wave])
        y[wave]=bloch(phase,coefficients,45,cols)@coeff[wave]
    return np.fft.ifftn(y,axes=(0,1,2,3)).real

def inverse_bound(n):
    """Exact rational majorant for sup ||H^-1-P_n(H)||, a=1/48,b=24.
    P_n is the Chebyshev truncation of 1/x on [a,b].
    q=(sqrt(1152)-1)/(sqrt(1152)+1)<943/1000;
    1/sqrt(ab)=sqrt(2)<=10/7.
    """
    assert 1152*57**2<1943**2 and Fraction(1,2)>=Fraction(49,100)
    q=Fraction(943,1000)
    return Fraction(20,7)*q**(n+1)/(1-q)

def inverse_polynomial(phase,n):
    a,b=1/48,24
    h=H(phase)
    t=(h-((a+b)/2)*np.eye(45))/((b-a)/2)
    q=(np.sqrt(b/a)-1)/(np.sqrt(b/a)+1)
    p=np.eye(45,dtype=complex)
    prev=p.copy();curr=t.copy()
    for k in range(1,n+1):
        p+=2*(-q)**k*curr
        prev,curr=curr,2*t@curr-prev
    return p/np.sqrt(a*b)

def bareiss_positive(matrix):
    """Exact integer Sylvester test (no floating eigenvalue verdict)."""
    mat=[list(map(int,row)) for row in matrix]
    n=len(mat);previous=1
    for k in range(n):
        pivot=mat[k][k]
        if pivot<=0:return False
        for i in range(k+1,n):
            for j in range(i,n):
                q,r=divmod(pivot*mat[i][j]-mat[i][k]*mat[k][j],previous)
                assert r==0
                mat[i][j]=q
        for i in range(k+1,n):
            for j in range(k+1,i):mat[i][j]=mat[j][i]
        for i in range(k+1,n):mat[i][k]=0
        previous=pivot
    return True

def verify(M):
    rng=np.random.default_rng(20261202)
    x=rng.normal(size=(M,)*4+(45,))
    u=rng.normal(size=(M,)*4+(4,))
    h0=real_action(x,M);h1=fourier_action(x,M,HCOEF,45)
    b0=real_action(u,M,RS);b1=fourier_action(u,M,BCOEF,4)
    assert np.max(np.abs(h0-h1))<3e-10
    assert np.max(np.abs(b0-b1))<3e-10
    uhat=np.fft.fftn(u,axes=(0,1,2,3))
    zhat=np.zeros((M,)*4+(45,),dtype=complex)
    smallest=100.
    for wave in product(range(M),repeat=4):
        phase=np.array([2*np.pi*k/M for k in wave])
        h=H(phase);b=B(phase)
        smallest=min(smallest,float(np.linalg.eigvalsh(h)[0]))
        zhat[wave]=-np.linalg.solve(h,b@uhat[wave])
        assert np.max(np.abs(h@zhat[wave]+b@uhat[wave]))<1e-9
        assert np.max(np.abs(schur(phase)@gradient(phase)))<1e-9,("Ward",wave)
    z=np.fft.ifftn(zhat,axes=(0,1,2,3)).real
    assert np.max(np.abs(real_action(z,M)+b0))<1e-9
    assert smallest>1/48-1e-10
    print("PASS",M,"min numerical eigen",smallest,
          "FFT/direct max diff",np.max(np.abs(h0-h1)))

def main():
    for (a,b,d),v in HCOEF.items():
        assert HCOEF.get((b,a,tuple(-x for x in d)))==v
    assert len(HCOEF)==673 and len(BCOEF)==42
    print("Exact integer Laurent terms H/B:",len(HCOEF),len(BCOEF))
    for n in (64,128,256,512):
        print("Chebyshev inverse op-norm error",n,float(inverse_bound(n)))
    for M in (2,3):verify(M)
    for phase in ((0.,0.,0.,0.),(1.1,.3,2.2,.7)):
        error=np.linalg.norm(inverse_polynomial(phase,40)@H(phase)-np.eye(45),ord=2)
        assert error<=24*float(inverse_bound(40))
    for flags in product((0,1),repeat=4):
        h=[[0]*45 for _ in range(45)]
        for (i,j,d),v in HCOEF.items():
            sign=-1 if sum(flags[k]*d[k] for k in AXES)%2 else 1
            h[i][j]+=sign*v
        shifted=[[9*h[i][j]-(i==j) for j in range(45)] for i in range(45)]
        assert bareiss_positive(shifted),flags
    for t in (0.3,0.1,0.03,0.01):
        p=np.array([t,0.,0.,0.])
        transverse=SELECTED.index((tuple(1 if j==2 else 0 for j in AXES),2))
        vec=np.eye(4,dtype=complex)[transverse]
        ratio=float(np.vdot(vec,schur(p)@vec).real/(abs(np.expm1(1j*t))**2))
        assert abs(ratio-1)<t*t
        print("Classical low-momentum Schur/Wilson ratio",t,ratio)
    print("PASS: exact finite M=2 spectral, M=2/3 FFT, saddle and Ward")

if __name__=="__main__":main()
