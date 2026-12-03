"""Render the solved face-integrated dipole transport (not physical Earth)."""
import argparse
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.colors import TwoSlopeNorm,Normalize
from mpl_toolkits.mplot3d.art3d import Poly3DCollection,Line3DCollection

def render(root):
    a=np.load(root/'baseline.npz'); b=np.load(root/'variant.npz')
    v,f,c=a['vertices'],a['faces'],a['centers']; active=a['active_faces']; L=a['L']; theta=a['theta']
    p0=a['power'].reshape(len(L),2,-1).sum(1); delta=b['power'].reshape(len(L),2,-1).sum(1)-p0
    ix=np.argsort(np.max(abs(delta),axis=1))[-28:]; bound=max(np.max(abs(p0[ix])),np.max(abs(delta[ix])))
    norm=TwoSlopeNorm(vmin=-bound,vcenter=0,vmax=bound); cmap=plt.get_cmap('RdBu_r')
    h=a['heat']; hd=b['heat']-h; hn=Normalize(vmin=h.min(),vmax=h.max()); dd=max(abs(hd)); dn=TwoSlopeNorm(vmin=-dd,vcenter=0,vmax=dd)
    fig=plt.figure(figsize=(12,6),layout='constrained')
    for j,(title,p,heat,hm,hc) in enumerate([('Baseline',p0,h,hn,'viridis'),('Variant minus baseline',delta,hd,dn,'PiYG')]):
        ax=fig.add_subplot(1,2,j+1,projection='3d'); ax.add_collection3d(Poly3DCollection(v[f],facecolors=plt.get_cmap(hc)(hm(heat)),edgecolors='none',alpha=.95))
        for i in ix:
            ph=np.arctan2(c[active[i],1],c[active[i],0]); th=theta[i]; r=L[i]*np.sin(th)**2
            xyz=np.c_[r*np.sin(th)*np.cos(ph),r*np.sin(th)*np.sin(ph),r*np.cos(th)]
            ax.add_collection3d(Line3DCollection(np.stack([xyz[:-1],xyz[1:]],axis=1),colors=cmap(norm((p[i,:-1]+p[i,1:])/2)),linewidths=1.6))
        ax.set(xlim=(-3.5,3.5),ylim=(-3.5,3.5),zlim=(-2,2),title=title); ax.set_box_aspect((7,7,4));ax.view_init(18,36);ax.set_axis_off()
    fig.colorbar(plt.cm.ScalarMappable(norm=norm,cmap=cmap),ax=fig.axes,shrink=.65,label='Signed integrated face-channel power (normalized)')
    fig.suptitle('Mapped dipole flux-coordinate transport | normalized reference\n28 selected faces; shell shading: baseline loss / loss change (separate scales)')
    fig.savefig(root/'mapped_flux_transport.png',dpi=155);plt.close(fig)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);render(p.parse_args().root)
