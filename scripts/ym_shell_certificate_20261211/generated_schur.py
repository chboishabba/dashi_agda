"""Actual depth-two additive raw chart, not compact generated loop vertices.
Numerical diagnostics of inherited relative derivative inequalities.
"""
import numpy as np, sympy as S
from scipy import sparse as sp
from scipy.linalg import cho_factor,cho_solve,eigvalsh
from itertools import product
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
try:
 from check_ym_actual_laurent_vertices import Geometry,Z
except ModuleNotFoundError:
 from regen import Geometry,Z
from certified import H as pinnedH

def lift(a):
 sites=list(product(range(2),repeat=4));index={x:i for i,x in enumerate(sites)};r,c=next(iter(a.values())).shape;rows={}
 for x in sites:
  for d,m in a.items():
   y=tuple((u+v)%2 for u,v in zip(x,d));s=tuple((u+v)//2 for u,v in zip(x,d));i,j=index[x],index[y];q=sp.coo_matrix(m);rr,cc,vv=rows.setdefault(s,([],[],[]));rr.extend((q.row+i*r).tolist());cc.extend((q.col+j*c).tolist());vv.extend(q.data.tolist())
 return {s:sp.coo_matrix((v,(r0,c0)),shape=(16*r,16*c)).tocsr() for s,(r0,c0,v) in rows.items()}
def matrix(a,den):
 b=a*den;assert all(x.q==1 for x in b);return np.array(b.tolist(),dtype=np.int64)
def raw():
 g=Geometry();A={k:matrix(v,16) for k,v in g.A.items()};B={k:matrix(v,1) for k,v in g.B.items()}
 # Source pin: original first relative Gram reconstructed from literal lift.
 h={}
 for k,a in A.items():
  for l,b in A.items():
   s=tuple(v-u for u,v in zip(k,l));h[s]=h.get(s,0)+a.T@b
 assert {k for k,v in h.items() if np.any(v)}==set(pinnedH)
 for k,v in pinnedH.items():assert np.array_equal(h[k],np.array(v*256,dtype=np.int64))
 rr=np.zeros((65,45),dtype=np.int64);rr[g.free,np.arange(45)]=1;U={Z:16*rr[:64].copy()}
 for i in range(4):
  for j in range(16):
   for e,d in [(g.l1[i,j],Z),(g.l2[i,j],Z),(g.r[i,j],tuple(g.rshift[i,j]))]:
    U.setdefault(d,np.zeros((64,45),dtype=np.int64))[g.cross==i]-=rr[e]
 A=lift(A);B=lift(B);outer={}
 for k,a in B.items():
  for l,b in U.items():
   s=tuple(u+v for u,v in zip(k,l));v=a@sp.csr_matrix(b);outer[s]=outer.get(s,sp.csr_matrix((1536,45),dtype=np.int64))+v
 W={k:sp.hstack((A.get(k,sp.csr_matrix((1536,720),dtype=np.int64)),outer.get(k,sp.csr_matrix((1536,45),dtype=np.int64))),format='csr') for k in A.keys()|outer.keys()}
 W={k:v for k,v in W.items() if v.nnz};return W

def run():
 W=raw();assert all(all(x in (0,1) for x in k) for k in W);keys={tuple(y-x for x,y in zip(k,l)) for k,v in W.items() for l,u in W.items() if (v.T@u).nnz};assert len(keys)==33 and all(max(map(abs,k))<=1 for k in keys);print('raw Gram possible support',len(keys),'coordinate degree 1',flush=True);print('actual joint raw shape',next(iter(W.values())).shape,'Laurent shifts',len(W),'ranges',[max(abs(k[i]) for k in W) for i in range(4)],flush=True)
 for k in [(0,0,0,0),(np.pi,0,0,0),(np.pi/3,np.pi/2,0,np.pi/4)]:
  V=[sum((np.exp(1j*np.dot(k,d))*(-1j*d[0])**j/(2 if j==2 else 1)*v.toarray()/16 for d,v in W.items()),np.zeros((1536,765),complex)) for j in range(3)]
  H=[sum((V[i].conj().T@V[j-i] for i in range(j+1)),np.zeros((765,765),complex)) for j in range(3)]
  n=720;A=[x[:n,:n] for x in H];B=[x[:n,n:] for x in H];D=[x[n:,n:] for x in H];fac=cho_factor(A[0]);G=cho_solve(fac,np.eye(n));L=np.vstack((-G@B[0],np.eye(45)))
  S0=L.conj().T@H[0]@L;S1=L.conj().T@H[1]@L;Y=(H[1]@L)[:n];S2=L.conj().T@H[2]@L-Y.conj().T@G@Y
  g=[G,-G@A[1]@G,G@A[1]@G@A[1]@G-G@A[2]@G]
  direct=[D[j]-sum((B[i].conj().T@g[m]@B[j-i-m] for i in range(j+1) for m in range(j-i+1)),np.zeros((45,45),complex)) for j in range(3)]
  err=max(np.max(np.abs(a-b)) for a,b in zip((S0,S1,S2),direct));assert err<1e-8
  a1=max(abs(eigvalsh(H[1],H[0])));a2=max(abs(eigvalsh(H[2],H[0])));e1=eigvalsh(S1,S0);e2=eigvalsh(S2,S0);assert max(abs(e1))<=a1+1e-8 and e2.min()>=-a2-a1*a1-1e-8 and e2.max()<=a2+1e-8
  print('k',k,'raw relative caps',a1,a2,'Schur relative ranges',[e1.min(),e1.max()],[e2.min(),e2.max()],'max jet discrepancy',err,flush=True)
if __name__=='__main__':run()
