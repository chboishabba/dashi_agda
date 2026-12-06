"""W100: sampled full frozen matrix admittance in the W97 outer chart."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import airy
import sympy as S

IDS=[(i,j) for i in range(5) for j in range(i,5)]
E=np.diag([-1.,1.,1.,1.,1.]);I=np.eye(15)
def pack(p):return np.array([p[i,j] for i,j in IDS])
def unpack(x):
 p=np.zeros((5,5),dtype=x.dtype)
 for v,(i,j) in zip(x,IDS):p[i,j]=p[j,i]=v
 return p

def lift(c):return np.column_stack([pack(-c.T@unpack(v)-unpack(v)@c) for v in I])
c=np.zeros((5,5));c[0,4]=c[4,0]=1;L0=lift(c);L=[];U=[]
for j in range(1,4):
 c=np.zeros((5,5));c[0,j]=c[j,0]=1;L.append(lift(c));c=np.zeros((5,5));c[j,4]=1;c[4,j]=-1;U.append(lift(c))
CUR=np.column_stack([pack(2*(unpack(v)-E*np.trace(E@unpack(v)))) for v in I]);LL=sum(a@a for a in L);UU=sum(a@a for a in U);LU=sum(a@b+b@a for a,b in zip(L,U));L00=L0@L0
V=np.eye(5);V[:,0]=[1,0,0,0,1];V[:,4]=[1,0,0,0,-1]
FREE=[(i,j) for i in range(4) for j in range(i,4)]

def geo(t,n):
 B=np.sqrt(1+t*t);a=t*np.cosh(n)-B*np.sinh(n);c=B*np.cosh(n)-t*np.sinh(n);return B,a,c,c/B

def outer(t,k,z):
 _,a,c,N=geo(t,.125);h=1/a;kn=-c/a;k0=-a/c
 C=np.zeros((5,5,5));C[0,4,0]=C[0,0,4]=k0
 for j in range(1,4):C[j,0,j]=C[j,j,0]=h;C[j,4,j]=-kn;C[j,j,4]=kn
 def rows(p,pt,pn):
  q=pt/N+pn;q=V.T@(q-E*np.trace(E@q)/2)@V
  D=np.zeros((5,5,5),complex);D[0]=pt/N;D[3]=1j*k/a*p;D[4]=pn
  cov=np.array([D[j]-C[j].T@p-p@C[j] for j in range(5)])
  g=np.einsum('a,aab->b',np.diag(E),cov)-np.einsum('ab,cba->c',E,D)/2
  return np.r_[[q[i,j] for i,j in FREE],V.T@g]
 zz=np.zeros((5,5));A=np.column_stack([rows(zz,zz,unpack(v)) for v in I]);H=np.column_stack([rows(unpack(v),z*unpack(v),zz) for v in I]);return -np.linalg.solve(A,H)

def normal(t,k,sigma,x):
 e=k**(-1/3);n=e*e*x;B,a,c,N=geo(t,n);h=1/a;k0=-a/c;kn=-c/a;z=1j*k/t+sigma/e
 b=np.sinh(n)*(t*c+B*a)/(t*t*c*c*a*a)
 principal=b/e**2+(2j*sigma/t+e*e*sigma*sigma)/N**2
 R=(3*h*z/N)*I+(2*z*k0/N-1/c**3+3*h*k0)*L0-2j*k*h*h*L[2]-2j*k*h*kn*U[2]+k0*k0*L00-h*h*LL-h*kn*LU-kn*kn*UU-CUR
 return principal*I+e**4*R,e*e*(-3*kn-k0)

def chart(t,k,sigma,tol):
 e=k**(-1/3);z=1j*k/t+sigma/e;D=.125/e**2;G=outer(t,k,z);start=-e*e*G
 def rhs(x,y):
  M=y.reshape(15,15);Q,b=normal(t,k,sigma,x);return (M@M+b*M-Q).ravel()
 sol=solve_ivp(rhs,(D,0),start.ravel(),rtol=tol,atol=tol*.05,method='DOP853');assert sol.success,sol.message
 M=sol.y[:,-1].reshape(15,15);A=2/(np.sqrt(1+t*t)*t**3);zeta=2j*sigma/t;f,fp,_,_=airy(zeta/A**(2/3));mu=-A**(1/3)*fp/f
 return dict(t=t,k=k,sigma=[sigma.real,sigma.imag],mu=[mu.real,mu.imag],error=float(np.linalg.norm(M-mu*I,2)),scaled_error=float(np.linalg.norm(M-mu*I,2)/e),steps=len(sol.t))

def exact():
 t,n=S.symbols('t n',positive=True);B=S.sqrt(1+t*t);a=t*S.cosh(n)-B*S.sinh(n);c=B*S.cosh(n)-t*S.sinh(n)
 assert S.simplify(t*c-B*a-S.sinh(n))==0
 assert S.simplify((t*c-B*a)*(t*c+B*a)-(t*t*c*c-B*B*a*a))==0
 q=S.Matrix(5,5,lambda i,j:S.Symbol('q%d%d'%(min(i,j),max(i,j))));r,h=S.symbols('r h');free=[q[i,j] for i,j in FREE];u=[q[i,4] for i in range(5)];rows=free+[q[4,j]+r*q[0,j]-2*h*q[3,j] for j in range(5)]
 assert S.Matrix(rows).jacobian(free+u).det()==1
 return 3

def main():
 p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--owner',action='store_true');a=p.parse_args();count=exact();owner_replay=False
 if a.owner:
  import check_engineered_gravity_w93_f8_normal as w93
  import check_engineered_gravity_w97_outer_subsidiary as w97
  w93.pins(False);coeff=w93.owner.coefficients();rng=np.random.default_rng(100)
  for t,k,sig in [(1.,512,1+.2j),(1.05,4096,.5-1j)]:
   e=k**(-1/3);z=1j*k/t+sig/e;G=outer(t,k,z);_,bc=w97.owner_matrix(t,k,.125);v=rng.normal(size=15)+1j*rng.normal(size=15);p0=w93.owner.unpack(v);np.testing.assert_allclose(G@v,w93.owner.pack(bc(p0,z*p0,np.zeros(5),np.zeros(10))),rtol=1e-11,atol=1e-10)
   for n in (0.,.03,.125):
    a0,c0,N,Nn,Nt=w93.owner.geo(t,n);Bt,_,_,B3,V0=coeff(t,n);C=w93.Collar(t,k,1,coeff);H=C.normal(z,(a0,c0,N,Nn,Nt,Bt,B3,V0));Q,b=normal(t,k,sig,n/e**2);np.testing.assert_allclose(Q,e**4*C.scale*H[15:,:15],rtol=1e-10,atol=1e-10);np.testing.assert_allclose(b*I,e**2*H[15:,15:],rtol=1e-10,atol=1e-10)
  owner_replay=True
 rows=[]
 for t,sigma in [(1.,1+.2j),(1.05,.5-1j)]:
  for k in (512,4096,32768):
   r=chart(t,k,sigma,2e-8);r2=chart(t,k,sigma,5e-9);r['refinement_error']=abs(r['error']-r2['error']);rows.append(r);print(r,flush=True)
  assert rows[-1]['error']<rows[-3]['error']
 out=dict(exact_controls=count,owner_replay=owner_replay,rows=rows,scope='sampled floating Riccati comparison of coefficient transcription; no certified rate or root exclusion from samples',physical_admission=False,uniform_all_frequency=False)
 a.receipt.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
