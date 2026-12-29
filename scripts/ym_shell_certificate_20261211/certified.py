"""Source-pinned positive Laurent interpolation and polynomial shell integral.
Numerical proposals only; directed verification assumes ordinary binary64 BLAS.
"""
import numpy as np,json,hashlib,time,sys,math
from pathlib import Path
from fractions import Fraction as Q
SOURCE='bfd4e182f2b923b9b371454cea36f0b988ddffff8e038eac0f0807136bc36eb3'
N=45
raw=Path('vertices.json').read_bytes();assert hashlib.sha256(raw).hexdigest()==SOURCE
d=json.loads(raw)
def arr(m):return np.array([[Q(v) for v in r] for r in m],dtype=object)
H={tuple(k[1:]):arr(a) for k,a in d['H']};B=[{}, {}, {}];C={}
for label,blocks in d['chunks'].items():
 kind,lo,hi=label.split(':');lo=int(lo);hi=int(hi)
 for k,a in blocks:
  j=k[0];key=tuple(k[1:]);m=arr(a)
  if kind=='bubble':B[j].setdefault(key,np.zeros((N,N),dtype=object))[:,lo:hi]+=m*(-1 if j==2 else 1)
  elif j==2:C.setdefault(key,np.zeros((N,N),dtype=object))[:,lo:hi]+=m*(-2 if kind=='transverse' else -1)
H1={k:-k[0]*a for k,a in H.items()};H2={k:-Q(k[0]**2,2)*a for k,a in H.items()}
polys=[H,H1,H2,*B,C];phase=[1,1j,1,1,1j,1,1]
for p in polys:assert all(max(map(abs,k))<=1 for k in p)

def eta(k):return 2.0**-49*(k+4)
def up(x):
 y=float(x)*(1+2**-40)+2**-900;assert math.isfinite(y) and y>=0;return math.nextafter(y,math.inf)
def norm(a):
 z=np.abs(a.real)+np.abs(a.imag);return up(max(float(z.sum(axis=-1).max()),float(z.sum(axis=-2).max())))
def add(a,b,s=1):
 x,e=a;y,f=b;return x+s*y,up(e+abs(s)*f+eta(1)*(1+norm(x)+abs(s)*norm(y)))
def mul(a,b):
 x,e=a;y,f=b;n,m=norm(x),norm(y);return x@y,up(e*m+f*n+e*f+eta(x.shape[-1])*(1+n*m))
def adj(a):return a[0].conj().swapaxes(-1,-2),a[1]
def scale(a,c):
 x,e=a;return c*x,up(abs(c)*e+eta(1)*(1+abs(c)*norm(x)))
def tr(a,b):
 x,e=a;y,f=b;n,m=norm(x),norm(y);d=x.shape[-1];v=np.sum(x*y.swapaxes(-1,-2),axis=(-2,-1)).real
 return v,up(d*(e*m+f*n+e*f+eta(d*d)*(1+n*m)))
def atan_series(n):return sum((Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(40)),Q(0))
PI=16*atan_series(5)-4*atan_series(239)
assert Q(3)<PI<Q(22,7)
assert Q(16,81*5**81)+Q(4,81*239**81)<Q(1,2**180)
assert Q(22,7)**64/math.factorial(64)<Q(1,2**170)
def roots(m):
 out=[]
 for j in range(m):
  x=2*PI*Q(j if 2*j<=m else j-m,m)
  re=sum(((-1)**l*x**(2*l)/math.factorial(2*l) for l in range(32)),Q(0));im=sum(((-1)**l*x**(2*l+1)/math.factorial(2*l+1) for l in range(32)),Q(0));out.append(complex(float(re),float(im)))
 return np.array(out)
def poly(p,ph):
 keys=np.array(list(p));a=np.array(list(p.values()),dtype=float);cap=up(sum(norm(x) for x in a));err=up(eta(len(keys))*(1+cap))
 def ev(idx,z):return ph*(z[(idx@keys.T)%len(z)]@a.reshape(len(keys),-1)).reshape(-1,N,N),err
 return ev

def poscheck(a):
 x,e=a;L=np.linalg.cholesky(x);T=np.linalg.inv(L);r=add((np.eye(N),0.),mul((L,0.),(T,0.)),-1);rc=up(norm(r[0])+r[1]);assert rc<1
 g=up(norm(T)/(1-rc));s=add(mul((L,0.),adj((L,0.))),a,-1);ec=up(norm(s[0])+s[1]);gap=Q(1)/Q(g)**2-Q(ec);assert gap>0
 return float(gap)
def atomic(p,d):
 p=Path(p);tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(d,indent=2)+'\n');tmp.replace(p)
def positivity(M=12):
 w=np.rint(2**16*np.sin(np.pi*np.arange(1,M)/M)).astype(np.int64);c=Q(sum(int(a)*int(b) for a,b in zip(w[:-1],w[1:])),sum(int(a)**2 for a in w));z=roots(M)
 hs=[poly({k:a*c**-sum(x!=0 for x in k) for k,a in p.items()},ph) for p,ph in zip([H,H1,H2],[1,1j,1])]
 path=Path("positivity_progress.json");old=json.loads(path.read_text()) if path.exists() else {"next":0,"mins":[1e100]*5};mins=old["mins"];t=time.time()
 start=old["next"];end=min(M**4,start+8192)
 for lo in range(start,end,128):
  hi=min(M**4,lo+128);idx=np.array(np.unravel_index(np.arange(lo,hi),(M,)*4)).T
  h,h1,h2=[p(idx,z) for p in hs];a=[add(h,(np.eye(N)/27,up(eta(1))),-1),add(scale(h,3),h1,1),add(scale(h,3),h1,-1),add(scale(h,8),h2,1),add(scale(h,8),h2,-1)]
  mins=[min(m,poscheck(x)) for m,x in zip(mins,a)];atomic(path,{"next":hi,"mins":mins})
  if hi%4096==0 or hi==M**4:print('certified',hi,'of',M**4,'margins',mins,'seconds',round(time.time()-t,2),flush=True)
 if end<M**4:return
 receipt={'source':SOURCE,'M':M,'weight_integers':w.tolist(),'c':str(c),'count':M**4,'inverse_cap':'27','relative_H1_cap':'3','relative_H2_cap':'8','min_verified_cholesky_margins':mins,'arithmetic':'binary64 residual checks with exact rational roots and coefficient caps'};atomic('positivity_receipt.json',receipt);print('PASS',receipt,flush=True)
if __name__=='__main__':positivity()
