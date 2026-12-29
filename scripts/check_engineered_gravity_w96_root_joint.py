"""W96: analytic original reduced root and joint inverse, frozen collar only.

A posteriori normalized complex null-vector contraction on the SAME analytic
frame as W95. IEEE binary64 + mpmath.iv assumptions; no continuum IBVP claim.
"""
import argparse,math,json,numpy as np
from pathlib import Path
from scipy.optimize import root
import check_engineered_gravity_w95_validated_normal as w

iv=w.iv;N=144;G=2**-43;T=w.TINY
# gamma_548 < 2^-43: <=30 complex dot terms and <=144 outer sums,
# including divisions and accumulation. W95 scalar lifts have <=11 terms.
def su(xs):
 s=0.
 for x in xs:s=w.add(s,float(x))
 return s
n=w.norm

def ball(a,e=0.):return np.asarray(a,dtype=complex),float(e)
def plus(a,b):
 x,e=a;y,f=b
 return x+y,su([e,f,w.mul(G,w.add(n(x),n(y))),T])
def scale(a,s,se=0.):
 x,e=a;sn=w.up(abs(s.real)+abs(s.imag))
 return s*x,su([w.mul(w.add(sn,se),e),w.mul(se,n(x)),w.mul(G,w.mul(sn,n(x))),T])
def prod(a,b):
 x,e=a;y,f=b;nx=n(x);ny=n(y)
 return w.mm(x,y),su([w.mul(w.add(nx,e),f),w.mul(e,ny),w.mul(G,w.mul(nx,ny)),T])
def poly(a,b,c):return a,scale(plus(b,scale(c,-1.)),.5),plus(scale(plus(b,c),.5),scale(a,-1.))
def at(p,u,r):
 a,b,c=p
 return plus(a,scale(plus(b,scale(c,u,r)),u,r)),plus(b,scale(scale(c,2.),u,r))
def embed(Y,deriv=False):
 y,e=Y;out=np.zeros((34,19),complex);out[:30,:15]=y
 if not deriv:out[30:,15:]=np.eye(4)
 return out,e

def conv(K,ke,kn,Y,ye,yn,j):
 # Binary64 direct complex real-product sum, with bounded accumulation count.
 a=K[:j];b=Y[j-1::-1];out=np.zeros((j,30,15));im=out.copy()
 for i in range(30):
  ar,ai=a.real[:,:,i,None],a.imag[:,:,i,None];br,bi=b.real[:,i,None,:],b.imag[:,i,None,:]
  out+=ar*br-ai*bi;im+=ar*bi+ai*br
 v=(out+1j*im).sum(axis=0)
 assert np.isfinite(v).all()
 e=su(w.add(w.mul(w.add(kn[i],ke[i]),ye[j-1-i]),w.mul(ke[i],yn[j-1-i])) for i in range(j))
 size=su(w.mul(kn[i],yn[j-1-i]) for i in range(j))
 return v,su([e,w.mul(G,size),T])

class Model:
 def __init__(self):
  self.t=iv.mpf(1);self.k=iv.mpf(32);self.z0=complex(.4884245637,18.29849587);vals=[];walls=[]
  old=w.GAMMA;w.GAMMA=G
  try:
   for shift in (0,1,-1):
    z=iv.mpc(self.z0.real,self.z0.imag)+shift;K,e,M,B,c=w.scalar_jets(self.t,self.k,z,N);vals.append(list(zip(K,e)));walls.append(w.wall_columns(self.t,self.k,z));print('jet',shift,flush=True)
  finally:w.GAMMA=old
  self.K=[poly(*p) for p in zip(*vals)];self.W=poly(*walls);self.q=w.center(-B/(c*self.k))
 def initial(self,z,outer,r):
  Q=np.zeros((30,15),complex);P=Q.copy();e=f=0.
  if outer=='incoming':
   v,ve=self.q;Q[:15]=np.eye(15);Q[15:]=z*v*np.eye(15);P[15:]=v*np.eye(15);zn=w.up(abs(z.real)+abs(z.imag));vn=w.up(abs(v.real)+abs(v.imag));e=su([w.mul(w.add(zn,r),ve),w.mul(r,vn),w.mul(G,w.mul(zn,vn)),T]);f=ve
  else:Q[15:]=np.eye(15)
  return (Q,e),(P,f)
 def approx(self,z,outer):
  u=z-self.z0;K=np.array([a[0]+u*(b[0]+u*c[0]) for a,b,c in self.K]);W=self.W[0][0]+u*(self.W[1][0]+u*self.W[2][0]);Y=np.zeros((N+1,30,15),complex);Y[0]=self.initial(z,outer,0)[0][0]
  for j in range(1,N+1):Y[j]=np.matmul(K[:j],Y[j-1::-1]).sum(axis=0)/j
  return W@embed((Y.sum(axis=0),0))[0]
 def locate(self,outer):
  def f(v):
   A=self.approx(complex(*v),outer)[:19];B=A[:15,:15];S=A[15:,15:]-A[15:,:15]@np.linalg.solve(B,A[:15,15:]);d=np.linalg.det(S);return [d.real,d.imag]
  sol=root(f,[self.z0.real,self.z0.imag],tol=1e-11);z=complex(*sol.x);A=self.approx(z,outer)[:19];_,s,V=np.linalg.svd(A);x=V[-1].conj();p=int(np.argmax(abs(x)));x/=x[p];x[p]=1
  print('candidate',outer,z,'shift',abs(z-self.z0),'sigma',s[-1],flush=True);return z,x,p
 def enclose(self,z,outer,r,derivative=True):
  assert .25<z.real<.9 and 10<z.imag<30 # exact Sterbenz subtraction
  u=z-self.z0;K,D=zip(*(at(p,u,r) for p in self.K));W,Wd=at(self.W,u,r)
  def arrays(b):return np.array([x for x,e in b]),np.array([e for x,e in b]),np.array([n(x) for x,e in b])
  K,ke,kn=arrays(K);D,de,dn=arrays(D);Y=np.zeros((N+1,30,15),complex);P=Y.copy();ye=np.zeros(N+1);pe=ye.copy();yn=ye.copy();pn=ye.copy()
  (Y[0],ye[0]),(P[0],pe[0])=self.initial(z,outer,r);yn[0]=n(Y[0]);pn[0]=n(P[0])
  for j in range(1,N+1):
   v,e=conv(K,ke,kn,Y,ye,yn,j);Y[j]=v/j;ye[j]=w.div(su([e,w.mul(G,n(v))]),j);yn[j]=n(Y[j])
   if derivative:
    v,e=conv(K,ke,kn,P,pe,pn,j);v2,e2=conv(D,de,dn,Y,ye,yn,j);v,e=plus((v,e),(v2,e2));P[j]=v/j;pe[j]=w.div(su([e,w.mul(G,n(v))]),j);pn[j]=n(P[j])
  R=w.add(r,1/16);rr=iv.mpf([-1,1])*iv.mpf(R);zz=iv.mpc(z.real,z.imag)+iv.mpc(rr,rr);_,_,M,B,c=w.scalar_jets(self.t,self.k,zz,0)
  q0=1+2*(abs(zz.real)+abs(zz.imag))*B/(c*self.k) if outer=='incoming' else iv.mpf(1)
  tail=w.bound(2*iv.exp(2*M)*q0*iv.mpf(2)**(-N))
  y=Y.sum(axis=0),su([su(ye),w.mul(G,su(yn)),tail,T]);p=P.sum(axis=0),su([su(pe),w.mul(G,su(pn)),w.mul(32,tail),T]);A=prod(W,embed(y));Ad=plus(prod(Wd,embed(y)),prod(W,embed(p,True))) if derivative else None
  return A,Ad,y,tail

def inverse(A):
 a,e=A;P=np.linalg.pinv(a);d=plus(ball(np.eye(a.shape[1])),scale(prod(ball(P),A),-1.));delta=w.add(n(d[0]),d[1]);return delta,w.div(n(P),math.nextafter(1-delta,-math.inf)) if delta<1 else None

def certify(model,z,x,p,outer,r):
 A0,_,_,_=model.enclose(z,outer,0,False);print('point',A0[1],flush=True);A,Ad,Y,tail=model.enclose(z,outer,r,True);a,ae=A;d,de=Ad;a=a[:19];d=d[:19];a0=A0[0][:19];free=np.delete(np.arange(19),p)
 X=ball(x[:,None],r);F=prod((a0,A0[1]),ball(x[:,None]));Jcol=prod((d,de),X);J=np.column_stack((a[:,free],Jcol[0]));je=w.add(ae,Jcol[1]);P=np.linalg.inv(J);defect=plus(ball(np.eye(19)),scale(prod(ball(P),(J,je)),-1.));delta=w.add(n(defect[0]),defect[1]);res=prod(ball(P),F);eta=w.add(n(res[0]),res[1]);margin=w.add(eta,w.mul(delta,r));joint,ib=inverse(A);frame,fb=inverse(Y)
 out=dict(outer=outer,z=[z.real,z.imag],radius=r,normal_order=N,tail=tail,point_error=A0[1],box_error=ae,derivative_error=de,root_defect=delta,root_residual=eta,root_margin=margin,root_certified=delta<1 and margin<r,joint_defect=joint,joint_inverse_bound=ib,frame_defect=frame,frame_inverse_bound=fb,positive_real=z.real>r);print(json.dumps(out),flush=True);return out

def main():
 p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--allow-extracted',action='store_true');p.add_argument('--radius',type=float,default=2e-6);a=p.parse_args()
 assert 0<a.radius<.01
 pins=w.w93.pins(a.allow_extracted)
 assert w.w93.blob(Path(w.__file__).read_text())=='85c3668d2a636bcf6b1ef75d28838ec56173e893'
 M=Model();z,x,p=M.locate('incoming');out=certify(M,z,x,p,'incoming',a.radius)
 # Retain signed complex normalized null-vector candidate, not a solver flag.
 rec=dict(pins=pins,w95_blob='85c3668d2a636bcf6b1ef75d28838ec56173e893',t=1,k=32,normal_order=N,gamma=G,root=out,pivot=p,x_real=x.real.tolist(),x_imag=x.imag.tolist(),physical_admission=False,variable_time_estimate=False,source_admission=False)
 a.receipt.write_text(json.dumps(rec,indent=2)+'\n')
 assert out['root_certified'] and out['joint_defect']<1 and out['frame_defect']<1 and out['positive_real']
if __name__=='__main__':main()
