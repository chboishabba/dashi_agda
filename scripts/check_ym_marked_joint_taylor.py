#!/usr/bin/env python3
"""Actual composed-chart SU2 regular marked Taylor coefficient, float64.
Formal (p^2,lambda) jets, no external finite differences or directed enclosure.
Full joint determinant includes prior and mixed shells; fixed raw chart.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
from itertools import product
from math import factorial
import numpy as np
import torch as t

Z=(0,0); IDX=sorted(product(range(3),range(2)),key=lambda a:(sum(a),a))
def c(x):return {Z:x}
def add(a,b):
    r=dict(a)
    for k,v in b.items():r[k]=r[k]+v if k in r else v
    return r
def mp(a,f):return {k:f(v) for k,v in a.items()}
def mul(a,b,op=lambda x,y:x*y):
    r={}
    for i,x in a.items():
        for j,y in b.items():
            k=(i[0]+j[0],i[1]+j[1])
            if k[0]<=2 and k[1]<=1:
                v=op(x,y);r[k]=r[k]+v if k in r else v
    return r
def mat(a,b):return mul(a,b,lambda x,y:x@y)
def adj(a):return mp(a,lambda x:x.conj().T)
def neg(a):return mp(a,lambda x:-x)
def cat(a,b):
    return {k:np.concatenate([a.get(k,np.zeros_like(a[Z])),b.get(k,np.zeros_like(b[Z]))],axis=1) for k in a.keys()|b.keys()}
def inv(a):
    g={Z:np.linalg.inv(a[Z])}
    for i in IDX[1:]:
        g[i]=-g[Z]@sum((v@g[(i[0]-j[0],i[1]-j[1])] for j,v in a.items() if j!=Z and j[0]<=i[0] and j[1]<=i[1]),np.zeros_like(a[Z]))
    return g
def phase(sh,k,s):
    # External p is in axis mu; k and s are vectors, real p.
    a=np.exp(1j*(sh@k));d=1j*(sh@s)
    return {(i,0):a*d**i/factorial(i) for i in range(3) if i==0 or np.any(d)}
def wmul(a,w):return mul(a,{Z:np.ones(len(w)),(0,1):w},lambda x,y:x*y[:,None])
def linear(l,k,s):
    ch=l.ch; R=l.R; J=l.V
    avg=add(c(R[ch.l1]+R[ch.l2]),mul(phase(l.rshift,k,s),c(R[ch.r]),lambda x,y:x[...,None]*y))
    U=add(c(R[:ch.E]),mp(avg,lambda x:-J@x.mean(1)))
    def curl(a):
        v={}
        for i,sgn in enumerate((1,1,-1,-1)):
            v=add(v,mul(phase(l.fshift[:,i],k,s),mp(a,lambda x:sgn*x[ch.faces[:,i]]),lambda x,y:x[:,None]*y))
        return v
    return U,c(J),curl(U),curl(c(J))
def joint(lifts,k,s,w):
    U,V,A,B=linear(lifts[0],k,s)
    if len(lifts)==2:
        U2,V2,_,_=linear(lifts[1],k,s)
        A,B=cat(A,mat(B,U2)),mat(B,V2)
    H=mat(adj(A),wmul(A,w)); C=mat(adj(A),wmul(B,w))
    return H,C

def ma(a,b):
    r=dict(a)
    for k,v in b.items():r[k]=add(r[k],v) if k in r else v
    return r
def mm(a,f):return {k:mp(v,f) for k,v in a.items()}
def br(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j or (i|j).bit_count()>3:continue
            k=i|j;v=mul(x,y,t.linalg.cross);out[k]=add(out[k],v) if k in out else v
    return out
def bch(a,b):
    h=br(a,b);return ma(ma(ma(a,b),h),mm(ma(br(a,h),mm(br(b,h),lambda x:-x)),lambda x:x/3))
def shift(a,sh,mom):
    return {k:mul(v,mp(phase(sh,*mom[k]),lambda x:t.as_tensor(x)),lambda x,y:x*y.reshape(y.shape+(1,)*(x.ndim-y.ndim))) for k,v in a.items()}
def lift(l,v,q,mom):
    ch=l.ch
    x=mm(v,lambda a:t.zeros((ch.E+1,)+a.shape[1:],dtype=t.complex128).index_copy(0,t.as_tensor(ch.free),a.to(t.complex128)))
    lx=bch(mm(x,lambda a:a[ch.l1]),mm(x,lambda a:a[ch.l2]));r=shift(mm(x,lambda a:a[ch.r]),l.rshift,mom)
    qq=mm(q,lambda a:-a[:,None,...]);u={}
    for degree in (1,2,3):
        res=bch(bch(bch(lx,mm(u,lambda a:a[:,None,:])),r),qq)
        for k,vv in res.items():
            if k.bit_count()==degree:u[k]=mp(vv,lambda a:-a.mean(1))
    return bch(mm(x,lambda a:a[:ch.E]),mm(u,lambda a:t.cat((a,t.zeros((1,)+a.shape[1:],dtype=t.complex128)),0)[ch.cross]))
def action(lifts,angles,q,rel,w):
    target=(1<<len(angles))-1
    mom={k:tuple(sum((angles[i][j] for i in range(len(angles)) if k>>i&1),np.zeros(4)) for j in (0,1)) for k in range(1,target+1)}
    for j in reversed(range(len(lifts))):q=lift(lifts[j],rel[j],q,mom)
    l=lifts[0];f=[shift(mm(q,lambda a:sgn*a[l.ch.faces[:,i]]),l.fshift[:,i],mom) for i,sgn in enumerate((1,1,-1,-1))]
    f=bch(bch(bch(*f[:2]),f[2]),f[3])
    def dotmask(a,b,m):
        v={}
        for i,x in a.items():
            if i&m==i and m^i in b:v=add(v,mul(x,b[m^i],lambda u,v:(u*v).sum(-1)))
        return v
    r=mp(dotmask(f,f,target),lambda a:a/2)
    if len(angles)==4:
        f1={k:v for k,v in f.items() if k.bit_count()==1}
        for i in range(1,target):
            if i.bit_count()==2:r=add(r,mp(mul(dotmask(f1,f1,i),dotmask(f1,f1,target^i)),lambda a:-a/24))
    return mp(mul(r,{Z:t.ones(len(w)),(0,1):t.as_tensor(w)},lambda x,y:x*y.reshape(y.shape+(1,)*(x.ndim-y.ndim))),lambda a:a.sum())

def block(lifts,k,s,w,stationary,polarization,quartic=False,colour=0,ks=None,probes=None):
    n=sum(l.ch.n for l in lifts);zero=np.zeros(4);ks=zero if ks is None else ks
    nx,ny=(n,n) if probes is None else (probes[0][Z].shape[1],probes[1][Z].shape[1])
    x=t.zeros(nx,requires_grad=True);y=t.zeros(ny,requires_grad=True);e=t.eye(3,dtype=t.complex128)
    q0=t.zeros((4,3),dtype=t.complex128);q0[polarization,2]=1
    q={1:c(q0)};angles=[(zero,s),(k,ks-s),(-k,-ks)]
    if quartic:q[2]=c(q0.conj());angles=[(zero,s),(zero,-s),(k,ks),(-k,-ks)]
    if probes is None:xp,yp=c(x.to(t.complex128)),c(y.to(t.complex128))
    else:
        xp=mp(probes[0],lambda a:t.as_tensor(a)@x.to(t.complex128));yp=mp(probes[1],lambda a:t.as_tensor(a)@y.to(t.complex128))
    rel=[];off=0
    for l in lifts:
        m=l.ch.n;v=mp(stationary,lambda a:t.as_tensor(a[off:off+m]));row={1:v}
        if quartic:row.update({2:mp(v,t.conj),4:mp(xp,lambda a:a[off:off+m,None]*e[colour]),8:mp(yp,lambda a:a[off:off+m,None]*e[colour])})
        else:row.update({2:mp(xp,lambda a:a[off:off+m,None]*e[1]),4:mp(yp,lambda a:a[off:off+m,None]*e[0])})
        rel.append(row);off+=m
    vals=action(lifts,angles,q,rel,w);out={}
    def hess(v):
        if not v.requires_grad:return np.zeros((ny,nx))
        gy=t.autograd.grad(v,y,create_graph=True,retain_graph=True,allow_unused=True)[0]
        if gy is None or not gy.requires_grad:return np.zeros((ny,nx))
        rows=[]
        eye=t.eye(ny)
        for i in range(0,ny,8):
            d=t.autograd.grad(gy,x,eye[i:i+8],is_grads_batched=True,retain_graph=True,allow_unused=True)[0]
            rows.append(np.zeros((min(8,ny-i),nx)) if d is None else d.detach().numpy())
        return np.concatenate(rows)
    for a in IDX:
        if a not in vals:out[a]=np.zeros((ny,nx),complex);continue
        v=vals[a];out[a]=(hess(v.real)+1j*hess(v.imag))/(2 if quartic else 1)
    return out

def trace_quartic(lifts,k,s,w,stationary,polarization,G,O,On,colour,batch=4):
    """Contract the actual quartic vertex directly; no dense Hessian or AD.
    G is the covariance in the selected probe coordinates. x=O G e_j,
    y=On e_j; both include their momentum/source jets. Each batch sums j.
    """
    xp=mat(O,G);n=G[Z].shape[0];zero=np.zeros(4);e=t.eye(3,dtype=t.complex128);out={}
    angles=[(zero,s),(zero,-s),(k,zero),(-k,zero)]
    with t.no_grad():
        for start in range(0,n,batch):
            end=min(start+batch,n);b=end-start
            q0=t.zeros((4,b,3),dtype=t.complex128);q0[polarization,:,2]=1
            q={1:c(q0),2:c(q0.conj())};rel=[];off=0
            for l in lifts:
                m=l.ch.n
                v=mp(stationary,lambda a:t.as_tensor(a[off:off+m,None,:]).expand(-1,b,-1))
                xx=mp(xp,lambda a:t.as_tensor(a[off:off+m,start:end,None])*e[colour])
                yy=mp(On,lambda a:t.as_tensor(a[off:off+m,start:end,None])*e[colour])
                rel.append({1:v,2:mp(v,t.conj),4:xx,8:yy});off+=m
            vals=mp(action(lifts,angles,q,rel,w),lambda a:a.real.item()/2)
            out=add(out,vals)
    return out

def inner(a,b):return mul(mp(a,np.conj),b,lambda x,y:np.sum(x*y))
def bubble(HL,HR,B):
    gl=np.linalg.inv(HL[Z]);gr=np.linalg.inv(HR[Z]);x={Z:gl@B[Z]@gr}
    for a in [(1,0),(0,1)]:
        r=B[a]-HL.get(a,np.zeros_like(gl))@x[Z]@HR[Z]-HL[Z]@x[Z]@HR.get(a,np.zeros_like(gr));x[a]=gl@r@gr
    A=mat(mat(HL,x),HR);res=add(B,neg(A))
    err=max(np.linalg.norm(res[a]) for a in (Z,(1,0),(0,1)))
    obj=add(mp(inner(B,x),lambda v:2*v.real),mp(inner(x,A),lambda v:-v.real))
    return obj,err

def haar(lifts,s,stationary,outer_only=False):
    out={};off=0
    for l in lifts:
        ch=l.ch;m=ch.n;v=mp(stationary,lambda a:a[off:off+m,2]);off+=m
        if outer_only and l is not lifts[-1]:continue
        def embed(a):
            z=np.zeros(ch.E+1,complex);z[ch.free]=a;return z
        z=mp(v,embed);left=mp(z,lambda a:a[ch.l1]+a[ch.l2]);right=mul(mp(z,lambda a:a[ch.r]),phase(l.rshift,np.zeros(4),s))
        h=add(mp(inner(v,v),lambda a:a.real/3),mp(add(mul(mp(left,np.conj),right,lambda a,b:(a*b).mean(1).sum()),neg(mul(mp(left,np.conj),right,lambda a,b:(a.mean(1)*b.mean(1)).sum()))),lambda a:4*a.real))
        out=add(out,h)
    return out

def evaluate(lifts,k,mu,nu,w):
    s=np.eye(4)[mu];zero=np.zeros(4);H,C=joint(lifts,zero,s,w)
    T=neg(mat(inv(H),C));q=np.zeros((4,3),complex);q[nu,2]=1;v=mp(T,lambda a:a@q)
    HL,_=joint(lifts,k,zero,w);HR,_=joint(lifts,k,-s,w)
    B=block(lifts,k,s,w,v,nu);R=block(lifts,k,s,w,v,nu,True,0);S=block(lifts,k,s,w,v,nu,True,2)
    G=inv(HL);td=mp(mat(G,add(mp(R,lambda a:2*a),S)),lambda a:.5*np.trace(a).real)
    if len(lifts)==1:
        I=c(np.eye(HL[Z].shape[0],dtype=complex));direct=add(trace_quartic(lifts,k,s,w,v,nu,G,I,I,0),mp(trace_quartic(lifts,k,s,w,v,nu,G,I,I,2),lambda a:.5*a))
        assert max(abs(td[a]-direct.get(a,0.)) for a in IDX)<1e-8
        print('direct quartic contraction comparator PASS',flush=True)
    bb,err=bubble(HL,HR,B);hh=haar(lifts,s,v)
    total=add(add(td,mp(bb,lambda a:-.5*a)),hh)
    return total,td,bb,hh,err

def shear(lifts,k,s,w):
    """Two-shell flat weighted horizontal chart; no background-dependent shear."""
    assert len(lifts)==2
    _,_,A,B=linear(lifts[0],k,s);U,V,_,_=linear(lifts[1],k,s)
    Hi=mat(adj(A),wmul(A,w));Ti=neg(mat(inv(Hi),mat(adj(A),wmul(B,w))))
    F=add(B,mat(A,Ti));K=mat(adj(F),wmul(F,w));Ho=mat(mat(adj(U),K),U)
    To=neg(mat(inv(Ho),mat(mat(adj(U),K),V)))
    C=mat(Ti,U);n,m=C[Z].shape
    outer=mp(C,lambda a:np.vstack((a,np.zeros((m,m),complex))))
    outer[Z][n:]=np.eye(m);inner=c(np.vstack((np.eye(n),np.zeros((m,n)))).astype(complex))
    T=add(mat(Ti,V),mat(C,To))
    T={a:np.vstack((T[a],To[a])) for a in IDX}
    return Hi,Ho,inner,outer,T

def linear_check(lifts,k,s,w):
    H,C=joint(lifts,k,s,w);Hi,Ho,I,O,T=shear(lifts,k,s,w)
    X=cat(I,O);A=mat(mat(adj(X),H),X);n=Hi[Z].shape[0];m=Ho[Z].shape[0]
    expected={a:np.block([[Hi.get(a,np.zeros((n,n))),np.zeros((n,m))],[np.zeros((m,n)),Ho.get(a,np.zeros((m,m)))]]) for a in IDX}
    defect=max(np.linalg.norm(A[a]-expected[a]) for a in IDX)
    residual=add(mat(H,T),C);err=max(np.linalg.norm(residual[a]) for a in IDX)
    print('joint weighted shell split',n,m,'congruence residual',defect,'saddle residual',err,flush=True)
    assert max(defect,err)<1e-7
    return defect,err

def report_outer_adjoint(total,lifts,k,mu,nu,w):
    """Separate only complete orientation-marked adjacent SU2 coefficients."""
    from check_ym_outer_direct_node import split_su2_node
    weights=np.asarray(w).reshape(-1,6)
    if not np.all(weights==weights[0]):
        raise ValueError('direct node reference requires plane-constant weights')
    direct,pure=split_su2_node(total,2**len(lifts),k,mu,nu,weights[0])
    print('outer direct p2 jets',direct,'pure adjoint p2 jets per CA',pure,flush=True)
    return direct,pure


def adjacent(lifts,k,mu,nu,w,part='all',split_adjoint=False):
    """Outer Schur determinant: subtract the actual inner determinant at same saddle.
    Both cross-shell orderings are retained at each node, not doubled.
    """
    if split_adjoint and part!='all':raise ValueError('complete adjacent node required for adjoint split')
    s=np.eye(4)[mu];zero=np.zeros(4);q=np.zeros((4,3),complex);q[nu,2]=1
    _,_,_,_,T=shear(lifts,zero,s,w);v=mp(T,lambda a:a@q)
    Hi,Ho,I,O,_=shear(lifts,k,zero,w);Hr,Hor,Ir,Or,_=shear(lifts,k,-s,w)
    _,_,_,On,_=shear(lifts,-k,zero,w);_,_,_,Onr,_=shear(lifts,-k,s,w)
    out={};errs=[]
    if part in ('all','tadpole','tadpole0'):
        out['tadpole0']=trace_quartic(lifts,k,s,w,v,nu,inv(Ho),O,On,0)
    if part in ('all','tadpole','tadpole2'):
        out['tadpole2']=mp(trace_quartic(lifts,k,s,w,v,nu,inv(Ho),O,On,2),lambda a:.5*a)
        out['haar']=haar(lifts,s,v,outer_only=True)
    if part in ('all','same'):
        B=block(lifts,k,s,w,v,nu,probes=(Or,On));bb,err=bubble(Ho,Hor,B);out['same']=mp(bb,lambda a:-.5*a);errs.append(err)
    if part in ('all','forward'):
        B=block(lifts,k,s,w,v,nu,probes=(Ir,On));bb,err=bubble(Ho,Hr,B);out['forward']=mp(bb,lambda a:-.5*a);errs.append(err)
    if part in ('all','reverse'):
        # Reverse ordered contribution equals forward at (-p,k-p) with conjugated mark.
        B=block(lifts,k,-s,w,mp(v,np.conj),nu,ks=-s,probes=(I,Onr));bb,err=bubble(Hor,Hi,B);out['reverse']=mp(bb,lambda a:-.5*a);errs.append(err)
    assert max(errs,default=0.)<1e-7
    print('adjacent',part,out,'first residuals',errs,flush=True)
    if part=='all':
        total={}
        for a in out.values():total=add(total,a)
        print('adjacent total',total,flush=True)
        if split_adjoint:report_outer_adjoint(total,lifts,k,mu,nu,w)
        if not np.any(k):assert abs(total[Z]+3.3770833333333385)<1e-7
        if np.all(w==w[0]):assert max(abs(total[a]) for a in IDX if a[1])<1e-7
    return out

def main():
    import argparse
    from check_ym_mixed_wave_generated import Mixed
    ap=argparse.ArgumentParser();ap.add_argument('--depth',type=int,default=1);ap.add_argument('--source',choices=['uniform','weighted','spatial','zero'],default='weighted');ap.add_argument('--node',type=int,nargs=4,default=[0]*4);ap.add_argument('--node-denominator',type=int,default=1,help='internal k/pi = node/denominator');ap.add_argument('--mode',choices=['joint','linear','adjacent'],default='joint');ap.add_argument('--part',choices=['all','tadpole','tadpole0','tadpole2','same','forward','reverse'],default='all');ap.add_argument('--split-adjoint',action='store_true');ap.add_argument('--receipt');a=ap.parse_args()
    if a.receipt and not (a.depth==2 and a.mode=='adjacent' and a.source!='spatial' and a.part in ('tadpole0','tadpole2','same','forward','reverse')):ap.error('--receipt requires one complete orientation-marked adjacent component')
    if a.split_adjoint and (a.source=='spatial' or a.part!='all' or not ((a.depth==1 and a.mode=='joint') or (a.depth==2 and a.mode=='adjacent'))):ap.error('--split-adjoint requires complete orientation-marked depth-one joint or depth-two adjacent node')
    from ym_marked_momentum import canonical_node, momentum
    node,den=canonical_node(a.node,a.node_denominator)
    lifts=Mixed(a.depth).lifts;ch=lifts[0].ch;k=np.array(momentum(node,den));w=np.ones(len(ch.faces)) if a.source=='uniform' else (np.arange(len(ch.faces))%6==0).astype(float) if a.source=='weighted' else (np.arange(len(ch.faces))//6%2==0).astype(float) if a.source=='spatial' else np.zeros(len(ch.faces))
    if a.mode=='linear':linear_check(lifts,k,np.eye(4)[0],w);return
    if a.mode=='adjacent':
        out=adjacent(lifts,k,0,1,w,a.part,split_adjoint=a.split_adjoint)
        if a.receipt:
            from pathlib import Path
            from ym_marked_shell_receipts import identity,producer_hashes,record,write
            weights=w.reshape(-1,6)
            if not np.all(weights==weights[0]):raise ValueError('receipt source is not plane-constant')
            key=identity(node,weights[0],producer_hashes(Path(__file__).resolve().parent),den)
            write(a.receipt,record(key,a.part,out))
        return
    total,td,bb,hh,err=evaluate(lifts,k,0,1,w);print('Taylor total',total,'tadpole',td,'bubble',bb,'Haar',hh,'first residual',err,flush=True)
    assert err<1e-7
    if a.split_adjoint:report_outer_adjoint(total,lifts,k,0,1,w)
    if a.source=='uniform':assert max(abs(total[b]) for b in IDX if b[1])<1e-7
    if a.depth==1 and not any(node):assert abs(total[Z]+.4583333333333333)<1e-8 and abs(total[2,0]-.2874348958333333)<1e-8
if __name__=='__main__':main()
