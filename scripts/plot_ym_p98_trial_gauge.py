"""Illustrative actual root-star minimization, numerical not certified."""
import sys
from itertools import combinations
import numpy as np
import matplotlib.pyplot as plt
from scipy.optimize import least_squares

edges=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
B=np.zeros((24,7))
for k,(i,j) in enumerate(edges):
    if i: B[k,i-1]=1
    if j: B[k,j-1]=-1
H=-np.linalg.solve(B.T@B,B.T); P=np.eye(24)+B@H
rng=np.random.default_rng(98412)
z=rng.normal(size=(24,3)); z[[k for k,(i,j) in enumerate(edges) if (i==0 or (i,j)==(1,2))]]=0
z/=np.linalg.norm(z)

def mul(a,b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]
def inv(a): return a*np.array([1,-1,-1,-1])
def exp(v):
    r=np.linalg.norm(v); return np.r_[np.cos(r),np.sinc(r/np.pi)*v]
def res(y,V):
    q=[np.array([1.,0,0,0])]+[exp(v) for v in y.reshape(7,3)]
    return np.concatenate([mul(mul(q[i],v),inv(q[j]))-np.array([1.,0,0,0]) for (i,j),v in zip(edges,V)])

ts=np.geomspace(.006,.5,18); er=[]; quad=[]; st=[]
for t in ts:
    V=np.array([exp(t*v) for v in z]); y0=(H@V[:,1:]).ravel()
    opt=least_squares(res,y0,args=(V,),gtol=1e-14,ftol=1e-14,xtol=1e-14)
    a=res(y0,V); m=res(opt.x,V); M=m@m/2
    er.append(max((a@a-m@m)/2,1e-20)); quad.append(abs(np.sum((P@(t*z))**2)/2-M)); st.append(np.linalg.norm(y0-opt.x))
fig,ax=plt.subplots(figsize=(8,4.5),layout='constrained')
ax.loglog(ts,er,'o-',label='Compact trial energy − minimum');ax.loglog(ts,quad,'s-',label='Absolute quadratic energy − minimum')
ax.loglog(ts,er[-1]*(ts/ts[-1])**4,'--',label='Quartic guide');ax.loglog(ts,quad[-1]*(ts/ts[-1])**3,':',label='Cubic guide')
ax.set(xlabel='Size of cycle perturbation',ylabel='Energy error',title='P.98: retain compact nonlinearity in the trial gauge');ax.grid(alpha=.2,which='both');ax.legend(fontsize=9)
fig.savefig(sys.argv[1] if len(sys.argv)>1 else 'ym_p98_trial_gauge.png',dpi=170)
print('numerical slopes',np.polyfit(np.log(ts[:10]),np.log(er[:10]),1)[0],np.polyfit(np.log(ts[:10]),np.log(quad[:10]),1)[0])
