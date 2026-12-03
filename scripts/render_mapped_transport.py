"""Visualize solved reference flux transport; no measured Poynting field."""
import argparse
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.colors import Normalize,TwoSlopeNorm
from mpl_toolkits.mplot3d.art3d import Line3DCollection,Poly3DCollection

def render(root):
    a=np.load(root/'footprint_baseline.npz');b=np.load(root/'footprint_variant.npz');x=a['xyz'];v=a['vertices'];f=a['faces'];g=a['metric'];p=a['power'];delta=b['power']-p
    shear=abs(g[:,:,0,1])/np.sqrt(g[:,:,0,0]*g[:,:,1,1]);power=(p[:,:-1]+p[:,1:])/2;dp=(delta[:,:-1]+delta[:,1:])/2
    limit=max(abs(power).max(),abs(dp).max());pn=TwoSlopeNorm(vmin=-limit,vcenter=0,vmax=limit);sn=Normalize(0,1)
    fig=plt.figure(figsize=(15,5.5),layout='constrained');
    for j,(title,val,norm,cmap) in enumerate([('Geometric cross-coupling',shear,sn,'viridis'),('Baseline signed transport',power,pn,'RdBu_r'),('Variant minus baseline',dp,pn,'RdBu_r')]):
        ax=fig.add_subplot(1,3,j+1,projection='3d');ax.add_collection3d(Poly3DCollection(1.0235434455047714*v[f],facecolors='lightgray',edgecolors='none',alpha=.8))
        for line,value in zip(x,val):
            seg=np.stack([line[:-1],line[1:]],axis=1);ax.add_collection3d(Line3DCollection(seg,colors=plt.get_cmap(cmap)(norm(value)),linewidths=1.5))
        ax.set(xlim=(-4,4),ylim=(-4,4),zlim=(-4,4),title=title);ax.set_box_aspect((1,1,1));ax.view_init(18,35);ax.set_axis_off()
    fig.colorbar(plt.cm.ScalarMappable(norm=sn,cmap='viridis'),ax=fig.axes[0],shrink=.55,label='Normalized metric off-diagonal')
    fig.colorbar(plt.cm.ScalarMappable(norm=pn,cmap='RdBu_r'),ax=fig.axes[1:3],shrink=.55,label='Signed integrated power (normalized)')
    fig.suptitle('IGRF13 main-field mapped transport | 43 sampled return paths | normalized reference\nGeometric field-line curves from 2017 coefficients; transport NOT calibrated Earth power')
    fig.savefig(root/'igrf_mapped_transport.png',dpi=160);plt.close(fig)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);render(p.parse_args().root)
