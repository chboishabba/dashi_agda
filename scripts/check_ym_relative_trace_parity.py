#!/usr/bin/env python3
"""Actual generated mixed-shell trace in whitened parity coordinates.
Keeps odd-odd contributions as a single squared norm, with direct H2 reaction.
Float64 check against original Taylor convolution; not directed loop arithmetic.
"""
import argparse,json
import numpy as np
from check_ym_mixed_wave_taylor import Taylor,mul,adj

def stiffness(h,k,s,history):
    # Literal first-shell supercell stiffness, not inverse differentiation.
    _,_,A,_=h.lifts[0].linear(k,s)
    out=[mul(adj(A),A)]
    for j in range(1,h.depth):
        U,_,_,_=h.lifts[j].linear(k,s)
        out.append(mul(mul(adj(U),history[j-1][2]),U))
    return out

def trace_parts(G,b,g,H):
    n=g.shape[1];I=np.eye(n)
    # Compare the actual direct H jets against the generated inverse identity.
    residue=mul(H,g)-np.stack((I,np.zeros_like(I),np.zeros_like(I)))
    assert np.max(abs(residue))<1e-8
    assert np.max(abs(H-adj(H)))<1e-8
    L=np.linalg.cholesky(G[0]);R=np.linalg.cholesky(g[0]);X=L.conj().T@b@R;Y=R.conj().T@H@R
    assert np.max(abs(Y[0]-I))<1e-8
    x0,x1,x2=X;y1,y2=Y[1:];e=x1-x0@y1
    sq=float(np.vdot(e,e).real);interf=float(2*np.vdot(x0,x2).real);react=float(-np.vdot(x0,x0@y2).real)
    result=np.array([np.vdot(x0,x0).real,2*np.vdot(x0,x1).real-np.vdot(x0,x0@y1).real,sq+interf+react])
    direct=np.trace(mul(mul(mul(G,b),g),adj(b)),axis1=1,axis2=2).real
    assert np.max(abs(direct-result))<1e-8*(1+np.max(abs(direct)))
    # Original six signed p^2 terms; compare their absolute budgets, not runtimes.
    raw=[float(np.trace(G[0]@b[i]@g[j]@b[2-i-j].conj().T).real) for i in range(3) for j in range(3-i)]
    assert abs(sum(raw)-result[2])<1e-8*(1+abs(result[2]))
    return result,{'odd_square':sq,'even_interference':interf,'even_hessian_reaction':react,'raw_abs':sum(map(abs,raw)),'grouped_abs':sum(map(abs,(sq,interf,react))),'inverse_defect':float(np.max(abs(residue))),'trace_defect':float(np.max(abs(direct-result)))}

def run(depth,k):
    h=Taylor(depth);G=h.history(tuple(k),0)[-1][0];hi=h.history(tuple(k),-1.);Hs=stiffness(h,k,-1.,hi)
    B=h.block(k);R=h.block(k,True,0);Z=h.block(k,True,2)
    td=.5*np.trace(mul(G,2*R+Z),axis1=1,axis2=2).real;ds=[];details=[];off=0
    for j,((g,_,_),H) in enumerate(zip(hi,Hs)):
        m=g.shape[1];b=B[:,:,off:off+m];off+=m
        v,d=trace_parts(G,b,g,H);ds.append(-v*(.5 if j==depth-1 else 1.));details.append(d)
        print('shell',j+1,json.dumps(d),flush=True)
    haar=h.haar();total=td+np.sum(ds,axis=0)+haar
    assert off==B.shape[2]
    if depth==2 and np.max(abs(k))<1e-10:assert abs(total[2]+.9762663087659784)<1e-8
    out={'depth':depth,'k':k.tolist(),'tadpole':td.tolist(),'debts':np.array(ds).tolist(),'haar':haar.tolist(),'total':total.tolist(),'details':details}
    print(json.dumps(out,allow_nan=False),flush=True);return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--depth',type=int,default=2);p.add_argument('--flags',type=int,nargs=4,default=[0]*4);a=p.parse_args();assert all(x in (0,1) for x in a.flags);run(a.depth,np.pi*np.array(a.flags))
