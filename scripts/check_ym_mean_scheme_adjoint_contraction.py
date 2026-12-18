#!/usr/bin/env python3
"""Contract the native explicit/implicit mean difference at p=0 to order p^2.
Exact M=2 Bloch sum; floating larger quadratures are diagnostics, not sign certificates.
"""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
import sympy as S

D=4; axes=range(D); offsets=list(product((0,1),repeat=D))
def step(x,i): return tuple(v+(j==i) for j,v in enumerate(x))
def label(x,i): return tuple(v//2 for v in x),tuple(v%2 for v in x),i
def tree(p,i): return p[i]==0 and all(p[j]==0 for j in range(i+1,D))
def selected(p,i): return p[i]==1 and all(p[j]==0 for j in axes if j!=i)
free=[(p,i) for p in offsets for i in axes if not tree(p,i) and not selected(p,i)]
ids={v:k for k,v in enumerate(free)}
C=[]; T=[]; A=[]; J=[]
for i in axes:
    row=defaultdict(Q)
    for p in offsets:
        t=defaultdict(Q)
        for x in (p,step(p,i)):
            r,z,j=label(x,i)
            if (z,j) in ids: t[ids[z,j],r]+=1
        T.append(dict(t))
        for k,v in t.items(): row[k]+=v/16
    C.append(dict(row))
for p in offsets:
    for i,j in combinations(axes,2):
        f=defaultdict(Q); w=defaultdict(Q)
        for x,k,sgn in ((p,i,1),(step(p,i),j,1),(step(p,j),i,-1),(p,j,-1)):
            r,z,k=label(x,k)
            if (z,k) in ids: f[ids[z,k],r]+=sgn
            if z[k]==1: w[k,r]+=sgn
        for (k,r),v in w.items():
            for (l,s),u in C[k].items(): f[l,tuple(a+b for a,b in zip(r,s))]-=v*u
        A.append({k:v for k,v in f.items() if v}); J.append({k:v for k,v in w.items() if v})

def exact(rows,n,phase=(0,0,0,0),derivative=None):
    mat=S.zeros(len(rows),n)
    for i,row in enumerate(rows):
        for (j,r),v in row.items():
            mat[i,j]+=S.Rational(v)*(-1)**sum(x*y for x,y in zip(r,phase))*(1 if derivative is None else r[derivative])
    return mat

def numerical(rows,n,p):
    mat=np.zeros((len(rows),n),complex)
    for i,row in enumerate(rows):
        for (j,r),v in row.items(): mat[i,j]+=float(v)*np.exp(1j*np.dot(r,p))
    return mat

def external():
    a=exact(A,45); j=exact(J,4); t=exact(T,45)
    assert j==S.zeros(96,4)
    g=(a.T*a).inv(method='DM')
    out=[]
    for mu in axes:
        jp=exact(J,4,derivative=mu)
        for nu in axes:
            if mu==nu: continue
            v=-g*a.T*jp[:,nu]; f=a*v+jp[:,nu]
            assert a.T*f==S.zeros(45,1)
            assert (f.T*f)[0]==1
            h=t*v
            coeff=S.zeros(4,64)
            for i in axes:
                hs=[h[16*i+y] for y in range(16)]; b=sum(hs)/16
                # -C_A/12 * mean(a_y^2 Cov(d,H)-a_y b Cov(d,h_y)).
                for y,hy in enumerate(hs): coeff[i,16*i+y]=(sum(x*x for x in hs)/16-hy*b)/192
            out.append((mu,nu,coeff))
    return out

def exact_cov():
    out=S.zeros(4,64); local=S.zeros(64,64); data=[]
    for phase in product((0,1),repeat=D):
        a=exact(A,45,phase); j=exact(J,4,phase); t=exact(T,45,phase)
        g=(a.T*a).inv(method='DM')
        out+=j.T*a*g*t.T/16
        local+=t*g*t.T/16
        b=a.T*j; data.append((phase,g,b,j.T*j-b.T*g*b,t))
    # Second Wick term: average (tau_y h_y - sigma_y H)/12.
    # Here sigma_y=Var(h_y), tau_y=Cov(h_y,H), per scalar colour.
    results=[]
    for phase,g,b,schur,t in data:
        L=S.zeros(4,45)
        for i in axes:
            rows=t[16*i:16*i+16,:]; mean=sum((rows[y,:] for y in range(16)),S.zeros(1,45))/16
            sig=[local[16*i+y,16*i+y] for y in range(16)]
            tau=[sum(local[16*i+y,16*i+w] for w in range(16))/16 for y in range(16)]
            L[i,:]=(sum((tau[y]*rows[y,:] for y in range(16)),S.zeros(1,45))-sum(sig)*mean)/192
        Qmat=-schur*L*g*b
        assert Qmat*S.Matrix([-2*f for f in phase])==S.zeros(4,1)
        results.extend(Qmat[i,i] for i in axes)
    print('exact full scheme-difference contraction nonzero diagonal entries',sum(bool(v) for v in results),'of',len(results),flush=True)
    print('exact full scheme-difference range',min(results),max(results),flush=True)
    return out

def numerical_cov(M):
    out=np.zeros((4,64),complex)
    for k in product(range(M),repeat=D):
        p=2*np.pi*np.array(k)/M
        a=numerical(A,45,p); j=numerical(J,4,p); t=numerical(T,45,p)
        out+=j.conj().T@a@np.linalg.solve(a.conj().T@a,t.conj().T)
    out/=M**D
    assert np.max(np.abs(out.imag))<1e-11
    return out.real

def modular(rows,n,z,prime):
    mat=np.zeros((len(rows),n),dtype=np.int64)
    for i,row in enumerate(rows):
        for (j,r),v in row.items():
            x=int(v.numerator)*pow(int(v.denominator),-1,prime)%prime
            for a,b in zip(z,r): x=x*pow(a,b,prime)%prime
            mat[i,j]=(mat[i,j]+x)%prime
    return mat

def mod_solve(a,b,p):
    a=np.concatenate((a,b),axis=1)%p; n=len(a)
    for k in range(n):
        piv=next((i for i in range(k,n) if a[i,k]),None)
        if piv is None: return None
        a[[k,piv]]=a[[piv,k]]
        a[k]=a[k]*pow(int(a[k,k]),-1,p)%p
        col=a[:,k].copy();col[k]=0
        a=(a-col[:,None]*a[k])%p
    return a[:,n:]

def reflection_orbits():
    # Algebraic specialization of the Laurent source at units in F_p.
    # Reciprocal phases implement the formal adjoint; this is a modular
    # regression, not an identity proof over the complex torus.
    total=0
    for p in (65521,65537):
        for seed in range(1,9):
            z=[2+seed*7+j*j+3*j for j in axes]
            acc=np.zeros((4,64),dtype=np.int64)
            for signs in product((-1,1),repeat=D):
                w=[pow(a,b,p) for a,b in zip(z,signs)]; wi=[pow(a,-1,p) for a in w]
                a=modular(A,45,w,p); ah=modular(A,45,wi,p).T
                jh=modular(J,4,wi,p).T; th=modular(T,45,wi,p).T
                x=mod_solve(ah@a%p,th,p)
                if x is None: break
                acc=(acc+(jh@a%p)@x)%p
            else:
                for i in axes:
                    assert not acc[i,16*i:16*i+16].any(),(p,seed,i)
                    total+=16
    assert total>=64
    print('modular full sign-orbit diagonal checks',total,flush=True)

def main():
    assert len(free)==45 and len(A)==96 and len(T)==64
    ex=external(); c=exact_cov()
    values=[-sum(x*y for x,y in zip(w,c)) for mu,nu,w in ex]
    assert values==[0]*12
    assert all(c[i,16*i+y]==0 for i in axes for y in range(16))
    avg=sum(values)/len(values)
    print('exact M=2 per-C_A transverse coefficients',values,flush=True)
    print('exact M=2 orientation mean',avg,float(avg),flush=True)
    ws=[np.array(w,dtype=float) for _,_,w in ex]
    for M in (2,4,6):
        cov=numerical_cov(M)
        vals=np.array([-np.sum(w*cov) for w in ws])
        if M==2: assert np.max(abs(vals-np.array(values,dtype=float)))<1e-12
        print('M',M,'per-C_A mean',vals.mean(),'range',vals.min(),vals.max(),flush=True)
    reflection_orbits()
    print('PASS finite exact and floating scheme-difference contraction; not full beta coefficient',flush=True)
if __name__=='__main__': main()
