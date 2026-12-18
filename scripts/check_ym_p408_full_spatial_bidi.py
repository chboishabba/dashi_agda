import numpy as np,json
rng=np.random.default_rng(369); L=(4,4,4,16); beta=2.3; q=.8; k=2; r=4
coords=np.indices(L); parity=[sum(coords[j] for j in range(4) if j!=i)%2 for i in range(4)]
def mul(a,b):
 x,y,z,w=np.moveaxis(a,-1,0); A,B,C,D=np.moveaxis(b,-1,0)
 return np.stack((x*A-y*B-z*C-w*D,x*B+y*A+z*D-w*C,x*C-y*D+z*A+w*B,x*D+y*C-z*B+w*A),axis=-1)
def cj(a):return a*np.array([1,-1,-1,-1])
def sh(a,j,d=1):return np.roll(a,-d,axis=j)
def rand(shape):
 z=rng.normal(size=shape+(4,));return z/np.linalg.norm(z,axis=-1,keepdims=True)
def heat(S):
 K=np.linalg.norm(S,axis=-1); axis=S/np.maximum(K[:,None],1e-300);axis[K==0]=[1,0,0,0]; n=len(K);t=np.empty(n);left=np.arange(n)
 while len(left):
  kk=K[left];hi=kk>=1;u=np.empty(len(left));p=np.empty(len(left));y=rng.gamma(1.5,1/np.maximum(kk[hi],1));u[hi]=1-y;p[hi]=np.sqrt(np.clip(1-y/2,0,1));u[~hi]=rand((sum(~hi),))[:,0];p[~hi]=np.exp(kk[~hi]*(u[~hi]-1));ok=rng.random(len(left))<p;t[left[ok]]=u[ok];left=left[~ok]
 v=rng.normal(size=(n,3));v/=np.linalg.norm(v,axis=1)[:,None];return mul(axis,np.column_stack((t,v*np.sqrt(np.maximum(0,1-t*t))[:,None])))
def staple(U,i,s):
 S=np.zeros(L+(4,))
 for j in range(4):
  if j==i:continue
  b=beta if 3 in (i,j) else s
  S+=b*(mul(mul(U[j],sh(U[i],j)),cj(sh(U[j],i)))+mul(mul(cj(sh(U[j],j,-1)),sh(U[i],j,-1)),sh(sh(U[j],j,-1),i)))
 return S
def plaq(U,i,j):return mul(mul(mul(U[i],sh(U[j],i)),cj(sh(U[i],j))),cj(U[j]))[...,0]
def update(U,s):
 for i in rng.permutation(4):
  for c in rng.permutation(2):
   m=parity[i]==c;U[i][m]=heat(staple(U,i,s)[m])
def obs(U):
 A=sum(plaq(U,i,j) for i in range(3) for j in range(i+1,3));f=beta*(1-A.mean(axis=(0,1,2))/3);C=lambda t:float(np.mean(f*np.roll(f,-t)));D=lambda t:C(t)-2*C(t+k)+C(t+2*k);d=D(r);e=D(r-k)-2*d+D(r+k);return A.sum(),d,e,(1-q)**2*d-q*e
def run(s,seed):
 global rng;rng=np.random.default_rng(seed);U=rand((4,)+L)
 for i in range(4):
  idx=(0,0,0,0);old=U[i][idx].copy();v=rand(());S=staple(U,i,s)[idx];act=lambda:sum((beta if 3 in (j,l) else s)*plaq(U,j,l).sum() for j in range(4) for l in range(j+1,4));b=act();U[i][idx]=v;assert abs(act()-b-np.dot(v-old,S))<1e-9;U[i][idx]=old
 for _ in range(16):update(U,s)
 ds=[]
 for _ in range(32):update(U,s);ds.append(obs(U))
 return np.array(ds)
if __name__=='__main__':
 out=[]
 for j,s in enumerate(np.linspace(0,beta,5)):
  ds=np.stack([run(s,369+10*j+i) for i in range(2)]);z=ds.reshape(-1,4);cov=lambda x:np.cov(x[:,0],x[:,3],ddof=1)[0,1];b=ds.reshape(8,8,4);rec=dict(s=float(s),mean=z.mean(axis=0).tolist(),cov=float(cov(z)),chain_cov=[float(cov(x)) for x in ds],batch_q_se=float(b[:,:,3].mean(axis=1).std(ddof=1)/np.sqrt(8)));out.append(rec);print(json.dumps(rec),flush=True)
 with open('/mnt/data/ym_bidi_spatial_score_results.json','w') as f:json.dump(out,f,indent=2)
