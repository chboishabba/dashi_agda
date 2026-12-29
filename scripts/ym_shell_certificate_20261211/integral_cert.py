"""Alias-free signed variational polynomial integration on the pinned source.
The trial coefficients are exact dyadic binary64 data; their construction is untrusted.
All certification uses independent source balls, rational roots and residual identities.
"""
from certified import *

def transform(c,D,i):
 n=c.shape[0];x=c.reshape(n,-1)
 a=(D[i:i+1].real@x+1j*(D[i:i+1].imag@x)).reshape((1,n,n,n,N,N))
 for axis in (1,2,3):
  a=np.moveaxis(a,axis,0);shape=a.shape;a=(D@a.reshape(shape[0],-1)).reshape((len(D),)+shape[1:]);a=np.moveaxis(a,0,axis)
 return a.reshape(-1,N,N)
def coeff_cap(c):
 v=np.zeros((N,N))
 for x in c:v+=np.abs(x).sum(axis=(0,1,2))
 # At most 28561 terms per matrix entry for R6.  Explicit generous sum guard.
 return up(norm(v)*(1+2**-29))
def frobsq(a):
 x,e=a;bn=x.shape[0];assert bn<=128 and x.shape[1:]==(N,N)
 v=float(np.sum(x.real*x.real+x.imag*x.imag));q=up(v*(1+2**-29))
 # For each matrix, Frobenius radius <= sqrt(N)*e. Triangle in all-node HS space.
 return up((math.sqrt(q)+math.sqrt(bn*N)*e)**2)
def rootup(q):
 if q==0:return Q(0)
 # sqrt rounded upward, exact check
 x=math.sqrt(float(q));x=math.nextafter(x,math.inf)
 while Q(x)**2<q:x=math.nextafter(x,math.inf)
 return Q(x)
def integrate(R=6,M=17):
 assert M==2*R+5 and R==6
 pos=json.loads(Path('positivity_receipt.json').read_text());assert pos['source']==SOURCE and pos['count']==12**4 and pos['inverse_cap']=='27' and pos['relative_H1_cap']=='3' and pos['relative_H2_cap']=='8'
 files=[Path(f'trial_R{R}_{j}_real.npy') for j in range(4)];n=2*R+1
 cs=[np.load(f,mmap_mode='r').reshape((n,)*4+(N,N)) for f in files]
 # each file is real, interpreted as imaginary only for the first external derivative
 path=Path(f'integral_R{R}_progress.json')
 if path.exists():
  s=json.loads(path.read_text());assert s['R']==R and s['M']==M and s['source']==SOURCE
 else:
  # The exact trial is frozen by file hash. FFT errors cannot enter the proof.
  digests=[]
  for f in files:
   h=hashlib.sha256()
   with f.open('rb') as fp:
    while b:=fp.read(4*1024*1024):h.update(b)
   digests.append(h.hexdigest())
  caps=[coeff_cap(c) for c in cs]
  # 4 direct complex dot stages of length n; roots have l1 error <2^-50.
  # Each entry majorized by absolute Laurent coefficient sum; factor 64 covers
  # all phase products (l1 norm <=2), 4 stages, and binary64 conversions.
  errors=[up(64*eta(n)*(1+c)) for c in caps]
  s={'R':R,'M':M,'source':SOURCE,'next':0,'mass':0,'trial_sha256':digests,'coefficient_caps':caps,'eval_errors':errors,'sum':'0','objective_radius':'0','residual_squares':['0']*4};atomic(path,s);print('trial caps',caps,'eval errors',errors,flush=True)
 z=roots(M);D=z[(np.outer(np.arange(M),np.arange(-R,R+1)))%M]
 ps=[poly(p,ph) for p,ph in zip(polys,phase)];start=s['next'];end=min((M+1)//2,start+2);t=time.time()
 for i in range(start,end):
  fi=[transform(c,D,i)*(1j if j==2 else 1) for j,c in enumerate(cs)];v=Q(0);er=Q(0);rs=[Q(0)]*4
  for lo in range(0,M**3,128):
   hi=min(M**3,lo+128);idx=np.column_stack((np.full(hi-lo,i),np.array(np.unravel_index(np.arange(lo,hi),(M,)*3)).T));h,h1,h2,b0,b1,b2,c=[p(idx,z) for p in ps]
   p,x0,x1,x2=[(a[lo:hi],s['eval_errors'][j]) for j,a in enumerate(fi)]
   r0=add(b0,mul(mul(h,x0),h),-1)
   r1=add(b1,mul(h,add(mul(x1,h),mul(x0,h1))),-1)
   r2=add(b2,mul(h,add(add(mul(x2,h),mul(x1,h1)),mul(x0,h2))),-1)
   r=add((np.eye(N),0.),mul(h,p),-1)
   # actual variational objective; the signs and physical odd-odd term are retained
   tv,te=tr(add(p,mul(adj(p),r)),c)
   for a,b in [(x0,add(b2,r2)),(x1,add(b1,r1)),(x2,add(b0,r0))]:
    w,e=tr(adj(a),b);tv-=w;te=up(te+e+eta(1)*(1+float(np.abs(tv).max())+float(np.abs(w).max())))
   v+=sum((Q(float(x)) for x in tv),Q(0));er+=(hi-lo)*Q(te)
   for j,a in enumerate([r0,r1,r2,r]):rs[j]+=Q(frobsq(a))
  weight=1 if i==0 else 2 # simultaneous conjugation of all coordinates
  s['sum']=str(Q(s['sum'])+weight*v);s['objective_radius']=str(Q(s['objective_radius'])+weight*er);s['residual_squares']=[str(Q(a)+weight*b) for a,b in zip(s['residual_squares'],rs)];s['mass']+=weight*M**3;s['next']=i+1;atomic(path,s)
  del fi
  print('certified slice',i+1,'/',(M+1)//2,'mass',s['mass'],'seconds',round(time.time()-t,2),'residual RMS',*[math.sqrt(float(Q(a)/s['mass'])) for a in s['residual_squares']],flush=True)
 if s['next']==(M+1)//2:
  assert s['mass']==M**4;mass=s['mass'];e=[27*rootup(Q(a)/mass) for a in s['residual_squares'][:3]]
  bubble=(e[1]+3*e[0])**2+2*e[0]*e[2]+8*e[0]**2
  tad=27*Q(6525,256)*Q(s['residual_squares'][3])/mass
  center=Q(s['sum'])/(2*mass)+Q(33,64);arith=Q(s['objective_radius'])/(2*mass);error=arith+(bubble+tad)/2;lo=center-error;hi=center+error
  receipt={**s,'center':str(center),'arithmetic_radius':str(arith),'bubble_error':str(bubble/2),'tadpole_error':str(tad/2),'lower':str(lo),'upper':str(hi),'center_float':float(center),'radius_float':float(error),'lower_float':float(lo),'upper_float':float(hi),'negative_pure_bracket':hi<-Q(25,128),'positive_adjoint_including_direct':lo>-Q(45,128),'scope':'continuous first-shell one-loop integral, exact alias-free polynomial objective and residual energy grid; not generated-shell running or L5'};atomic('integral_receipt.json',receipt);print('FINAL',receipt['center_float'],receipt['radius_float'],receipt['lower_float'],receipt['upper_float'],receipt['negative_pure_bracket'],receipt['positive_adjoint_including_direct'],flush=True)
if __name__=='__main__':integrate()
