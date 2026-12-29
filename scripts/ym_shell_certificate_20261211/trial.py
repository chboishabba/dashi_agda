import numpy as np,json,hashlib,time,sys
from fractions import Fraction as Q
from pathlib import Path
SOURCE='bfd4e182f2b923b9b371454cea36f0b988ddffff8e038eac0f0807136bc36eb3'
N=45
raw=Path('vertices.json').read_bytes();assert hashlib.sha256(raw).hexdigest()==SOURCE
d=json.loads(raw)
def arr(m):return np.array([[float(Q(v)) for v in r] for r in m])
H={tuple(k[1:]):arr(a) for k,a in d['H']};B=[{}, {}, {}];C={}
for label,blocks in d['chunks'].items():
 kind,lo,hi=label.split(':');lo=int(lo);hi=int(hi)
 for k,a in blocks:
  j=k[0];key=tuple(k[1:]);m=arr(a)
  if kind=='bubble':B[j].setdefault(key,np.zeros((N,N)))[:,lo:hi]+=m*(1,1j,-1)[j] if j!=1 else m # convert separately
  elif j==2:C.setdefault(key,np.zeros((N,N)))[:,lo:hi]+=m*(-2 if kind=='transverse' else -1)
B[1]={k:1j*a for k,a in B[1].items()}
H1={k:-1j*k[0]*a for k,a in H.items()};H2={k:-k[0]**2*a/2 for k,a in H.items()}
polys=[H,H1,H2,*B,C]
def evalpoly(p,idx,M):
 keys=np.array(list(p));m=np.stack(list(p.values())).reshape(len(keys),-1);return (np.exp(2j*np.pi/M*(idx@keys.T))@m).reshape(-1,N,N)
def tr(a,b):return np.einsum('...ij,...ji->...',a,b).real
def ip(a,b):return np.einsum('...ij,...ij->...',a.conj(),b).real

def proposal(R,M):
 shape=(M,)*4+(N,N);fields=[np.empty(shape,dtype=np.complex128) for j in range(4)];flat=[a.reshape(-1,N,N) for a in fields]
 t=time.time()
 for lo in range(0,M**4,128):
  hi=min(M**4,lo+128);idx=np.array(np.unravel_index(np.arange(lo,hi),(M,)*4)).T
  h,h1,h2,b0,b1,b2,c=[evalpoly(p,idx,M) for p in polys]
  g=np.linalg.inv(h);g1=-g@h1@g;g2=g@h1@g@h1@g-g@h2@g
  flat[0][lo:hi]=g;flat[1][lo:hi]=g@b0@g;flat[2][lo:hi]=g@(b1@g+b0@g1);flat[3][lo:hi]=g@(b2@g+b1@g1+b0@g2)
 print('sample seconds',time.time()-t,flush=True)
 keys=np.arange(-R,R+1)%M;ix=np.ix_(keys,keys,keys,keys)
 for j in range(4):
  f=np.fft.fftn(fields[j],axes=(0,1,2,3))/M**4 # evaluation exp(+i*k*d)
  f=f[ix].copy()
  # exact dyadic coefficients; no FFT accuracy assumption
  f=np.rint(f.real*2**40)/2**40+1j*np.rint(f.imag*2**40)/2**40
  if j==0:f=(f+f[::-1,::-1,::-1,::-1].conj().swapaxes(-1,-2))/2
  np.save(f"trial_R{R}_{j}.npy",f);print("saved",j,time.time()-t,flush=True)

def transform(coeff,theta,axes=(0,1,2,3)):
 for axis,w in zip(axes,theta):
  coeff=np.moveaxis(coeff,axis,0);shape=coeff.shape;coeff=(w@coeff.reshape(shape[0],-1)).reshape((len(w),)+shape[1:]);coeff=np.moveaxis(coeff,0,axis)
 return coeff

def check(R,M):
 assert M>=2*R+5
 fields=[np.load(f'trial_R{R}_{j}.npy') for j in range(4)];D=np.exp(2j*np.pi/M*np.outer(np.arange(M),np.arange(-R,R+1)))
 # use first-axis slices to bound memory
 total=0;rs=np.zeros(3);ts=0;t=time.time();maxg=0;maxa=np.zeros(2)
 for i in range(M):
  fi=[transform(a,[D[i:i+1],D,D,D]).reshape(-1,N,N) for a in fields]
  for lo in range(0,M**3,128):
   hi=min(M**3,lo+128);idx=np.column_stack((np.full(hi-lo,i),np.array(np.unravel_index(np.arange(lo,hi),(M,)*3)).T))
   h,h1,h2,b0,b1,b2,c=[evalpoly(p,idx,M) for p in polys];p,x0,x1,x2=[a[lo:hi] for a in fi]
   r0=b0-h@x0@h;r1=b1-h@(x1@h+x0@h1);r2=b2-h@(x2@h+x1@h1+x0@h2)
   r=np.eye(N)-h@p
   obj=tr(p+p.conj().swapaxes(-1,-2)@r,c)-(ip(x0,b2+r2)+ip(x1,b1+r1)+ip(x2,b0+r0))
   total+=obj.sum();rs+=np.array([np.sum(np.abs(v)**2) for v in [r0,r1,r2]]);ts+=np.sum(np.abs(r)**2)
  print('slice',i+1,'/',M,'seconds',round(time.time()-t,2),flush=True)
 e=48*np.sqrt(rs/M**4);a1=95100712103/983014490;a2=19063648797/393205796
 budget=((e[1]+a1*e[0])**2+2*e[0]*e[2]+a2*e[0]**2+48*(6525/256)*ts/M**4)/2
 print('center',total/(2*M**4)+33/64,'residual RMS',np.sqrt(rs/M**4),'tad RMS',np.sqrt(ts/M**4),'rough budget',budget,flush=True)
if __name__=='__main__':
 R=int(sys.argv[2]);M=int(sys.argv[3]);(proposal if sys.argv[1]=='proposal' else check)(R,M)
