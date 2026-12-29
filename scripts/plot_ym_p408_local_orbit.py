import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
fig, ax = plt.subplots(1,3,figsize=(13,4.4),layout='constrained')
fig.suptitle('P.408 · Three nearby observations recover the spatial rotation orbit',fontsize=16,fontweight='bold')
a=ax[0]; a.set_title('1. Translate before averaging',loc='left',fontweight='bold'); a.set_xlim(-.5,3);a.set_ylim(-.5,3.2);a.axis('off')
for j in range(3):
    a.plot([0,1,2],[2.4-j*.85]*3,'o-',lw=1.4,ms=9)
    for k in range(3): a.text(k,2.4-j*.85+.17, f'${["a","b","c"][k]}^{j}$',ha='center',fontsize=12)
    a.text(2.45,2.4-j*.85, f'$3y_{j}$',va='center',fontsize=12)
for k,label in enumerate(['original','rotated','rotated twice']):a.text(k,-.05,label,ha='center',fontsize=9)
a.text(-.35,.15,'Each row is one invariant observation.',fontsize=10)
a=ax[1]; a.set_title('2. Distinct phases permit recovery',loc='left',fontweight='bold'); a.add_patch(Circle((0,0),1,fill=False,color='0.65')); angles=[.2,2.05,4.15]; pts=np.c_[np.cos(angles),np.sin(angles)]
for j,(x,y) in enumerate(pts):
    a.plot(x,y,'o',ms=9);a.text(1.15*x,1.15*y,['a','b','c'][j],ha='center',va='center',fontsize=13)
for k in range(3):a.plot(*pts[[k,(k+1)%3]].T,ls='--',color='0.4')
a.set_aspect('equal');a.set_xlim(-1.45,1.45);a.set_ylim(-1.65,1.4);a.axis('off');a.text(0,-1.38,'If the phases differ, the three\nobservations separate all three amplitudes.',ha='center',fontsize=10)
a=ax[2];u=np.linspace(-1,1,401);X,Y=np.meshgrid(u,u);p1=X;p2=-X/2+np.sqrt(3)*Y/2;p3=-X/2-np.sqrt(3)*Y/2
D=np.abs((np.exp(1j*p1)-np.exp(1j*p2))*(np.exp(1j*p1)-np.exp(1j*p3))*(np.exp(1j*p2)-np.exp(1j*p3)));D[X*X+Y*Y>1]=np.nan
im=a.imshow(D,extent=(-1,1,-1,1),origin='lower',cmap='viridis');a.set_xlabel('transverse momentum 1');a.set_ylabel('transverse momentum 2');fig.colorbar(im,ax=a,shrink=.75,label='absolute determinant');a.set_title('3. Collision planes have zero spectral mass',loc='left',fontweight='bold',fontsize=11)
fig.savefig('ym_p408_local_orbit.png',dpi=180)
