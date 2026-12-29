"""P98 exact factor geometry and analytic singleton comparison."""
import sys
import numpy as np
import matplotlib.pyplot as plt
from itertools import combinations
from scipy.special import ive

fig, ax = plt.subplots(1, 2, figsize=(11.5, 4.6), layout='constrained')
fig.suptitle('P.98 | Signed induced action on the original SU(2) factors', fontweight='bold', fontsize=15)
a=ax[0]
xy=np.array([(np.cos(t),np.sin(t)) for t in np.pi/2+np.arange(8)*np.pi/4])
cycle=[(0,2),(2,4),(0,4)]
for i,j in combinations(range(8),2):
    if i//2!=j//2:
        a.plot(xy[[i,j],0],xy[[i,j],1],color='#b8c1cc',lw=1,zorder=1)
for i,j in cycle:
    a.plot(xy[[i,j],0],xy[[i,j],1],color='#087e8b',lw=3,zorder=2)
for i,(x,y) in enumerate(xy):
    a.scatter(x,y,c=['#2563eb','#d97706','#7c3aed','#475569'][i//2],s=100,zorder=3)
    a.text(1.19*x,1.19*y,str(i),ha='center',va='center')
a.set_title('Actual root-star graph: 24 transports',loc='left')
a.set(xlim=(-1.4,1.4),ylim=(-1.35,1.35),aspect='equal');a.axis('off')
a.text(0,-1.3,'A closed wire detects ordered holonomy, not a gauge gradient.',ha='center',fontsize=9)

a=ax[1];beta=5.; r=np.linspace(0,6,250);t=beta*r
logz=np.zeros_like(t); keep=t>0
logz[keep]=np.log(2*ive(1,t[keep])/t[keep])+t[keep]
c=ive(2,6*beta)/ive(1,6*beta)
M=6-r; exact=logz[-1]-logz
assert np.all(exact>=-1e-12) and np.all(exact<=beta*c*M+1e-11)
a.plot(M,beta*M,ls='--',color='#475569',label='Classical minimum βM')
a.plot(M,beta*c*M,color='#d97706',lw=2,label='Upper bound βcM')
a.plot(M,exact,color='#087e8b',lw=2.5,label='Exact generated F − F(flat)')
a.set(title='Literal singleton integral, β = 5',xlabel='Classical frustration M = 6 − |Σ V|',ylabel='Dimensionless action difference');a.grid(alpha=.2);a.legend(fontsize=9,loc='upper left')
fig.savefig(sys.argv[1] if len(sys.argv)>1 else 'ym_p98_twisted_wire.png',dpi=180)
