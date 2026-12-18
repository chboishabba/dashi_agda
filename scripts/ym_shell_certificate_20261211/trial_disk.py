from trial import *
from numpy.lib.format import open_memmap

def sample(R,M):
 shape=(M**4,N*N);path=Path(f'sample_R{R}_progress.json');state=json.loads(path.read_text()) if path.exists() else {'next':0,'M':M,'R':R};assert state['R']==R and state['M']==M
 files=[f'sample_R{R}_{j}.npy' for j in range(4)];fs=[open_memmap(f,mode='r+' if path.exists() else 'w+',dtype=np.complex128,shape=shape) for f in files]
 t=time.time();start=state['next'];end=min(M**4,start+8192)
 for lo in range(start,end,128):
  hi=min(end,lo+128);idx=np.array(np.unravel_index(np.arange(lo,hi),(M,)*4)).T
  h,h1,h2,b0,b1,b2,c=[evalpoly(p,idx,M) for p in polys];g=np.linalg.inv(h);g1=-g@h1@g;g2=g@h1@g@h1@g-g@h2@g
  for f,v in zip(fs,[g,g@b0@g,g@(b1@g+b0@g1),g@(b2@g+b1@g1+b0@g2)]):f[lo:hi]=v.reshape(hi-lo,-1)
  if hi%1024==0 or hi==end:
   for f in fs:f.flush()
   state['next']=hi;tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(state));tmp.replace(path)
 print('sample',end,'/',M**4,'seconds',time.time()-t,flush=True)

def fft(R,M,j):
 path=Path(f'fft_R{R}_{j}_progress.json');state=json.loads(path.read_text()) if path.exists() else {'next':0,'M':M,'R':R,'j':j};assert state['M']==M and state['R']==R and state['j']==j
 assert json.loads(Path(f'sample_R{R}_progress.json').read_text())['next']==M**4
 f=np.load(f'sample_R{R}_{j}.npy',mmap_mode='r');n=2*R+1
 out=open_memmap(f'trial_R{R}_{j}_real.npy',mode='r+' if path.exists() else 'w+',dtype=np.float64,shape=(n**4,N*N))
 keys=np.arange(-R,R+1)%M;ix=np.ix_(keys,keys,keys,keys);t=time.time();start=state['next'];end=min(N*N,start+512)
 for lo in range(start,end,32):
  hi=min(end,lo+32);a=np.array(f[:,lo:hi]).reshape((M,)*4+(hi-lo,));a=np.fft.fftn(a,axes=(0,1,2,3))/M**4;a=a[ix].reshape(-1,hi-lo);v=a.imag if j==2 else a.real;out[:,lo:hi]=np.rint(v*2**40)/2**40
  if hi%128==0 or hi==end:
   out.flush();state['next']=hi;tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(state));tmp.replace(path)
 print('fft',j,end,'/',N*N,'seconds',time.time()-t,flush=True)
 if end==N*N:
  if j==0:
   # Hermitian Laurent proposal exactly, averaging dyadics.
   a=out.reshape((n,)*4+(N,N));b=a[::-1,::-1,::-1,::-1].swapaxes(-1,-2)
   # Full copy ~0.46 GB, within budget.
   a[:]=(a+b)/2;out.flush()
  Path(f'sample_R{R}_{j}.npy').unlink()
if __name__=='__main__':
 R=int(sys.argv[2]);M=int(sys.argv[3]);sample(R,M) if sys.argv[1]=='sample' else fft(R,M,int(sys.argv[4]))
