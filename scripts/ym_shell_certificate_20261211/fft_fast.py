from trial import *
from scipy import fft
from numpy.lib.format import open_memmap
R,M,j=map(int,sys.argv[1:]);n=2*R+1;t=time.time();f=np.load(f'sample_R{R}_{j}.npy',mmap_mode='r');out=open_memmap(f'trial_R{R}_{j}_real.npy',mode='w+',dtype=np.float64,shape=(n**4,N*N));keys=np.arange(-R,R+1)%M;ix=np.ix_(keys,keys,keys,keys)
# entire contiguous field, in-place pocketfft, batched column extraction
x=np.array(f).reshape((M,)*4+(N*N,));del f
x=fft.fftn(x,axes=(0,1,2,3),overwrite_x=True,workers=4);x/=M**4
for lo in range(0,N*N,64):
 hi=min(lo+64,N*N);v=x[...,lo:hi][ix].reshape(-1,hi-lo);v=v.imag if j==2 else v.real;out[:,lo:hi]=np.rint(v*2**40)/2**40
out.flush();del x
if j==0:
 a=out.reshape((n,)*4+(N,N));b=a[::-1,::-1,::-1,::-1].swapaxes(-1,-2);a[:]=(a+b)/2;out.flush()
Path(f'fft_R{R}_{j}_progress.json').write_text(json.dumps({'next':N*N,'M':M,'R':R,'j':j}));Path(f'sample_R{R}_{j}.npy').unlink();print('PASS field',j,'seconds',time.time()-t,flush=True)
