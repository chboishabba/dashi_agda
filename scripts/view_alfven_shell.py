"""Computed normalized flux-ribbon power visualization; analytic dipole curves."""
import argparse,json
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.colors import TwoSlopeNorm
from mpl_toolkits.mplot3d.art3d import Poly3DCollection,Line3DCollection


def curve(a,b):
    u=a+b;u/=np.linalg.norm(u);z=u[2];L=1/(1-z*z);lon=np.arctan2(u[1],u[0]);th=np.linspace(np.arccos(z),np.pi-np.arccos(z),400)
    r=L*np.sin(th)**2; p=np.c_[r*np.sin(th)*np.cos(lon),r*np.sin(th)*np.sin(lon),r*np.cos(th)]
    ds=np.r_[0,np.cumsum(np.linalg.norm(np.diff(p,axis=0),axis=1))];ds/=ds[-1]
    return np.column_stack([np.interp(np.linspace(0,1,65),ds,p[:,i]) for i in range(3)])


def render(root):
    d=np.load(root/'flux_fields.npz'); v,f,p=d['vertices'],d['faces'],d['pairs']; base=d['base_power']; delta=d['variant_power']-base
    # Select strongest change in power, thin to representative ribbons.
    idx=np.argsort(np.max(abs(delta),axis=1))[-28:]; curves=[curve(v[p[i,0]],v[p[i,1]]) for i in idx]
    vmax=max(np.max(abs(base[idx])),np.max(abs(delta[idx]))); norm=TwoSlopeNorm(vmin=-vmax,vcenter=0,vmax=vmax)
    fig=plt.figure(figsize=(12,6),layout='constrained'); cmap=plt.get_cmap('RdBu_r')
    for j,(title,power,heat) in enumerate([('Baseline',base,d['base_heat']),('Variant minus baseline',delta,d['variant_heat']-d['base_heat'])]):
        ax=fig.add_subplot(1,2,j+1,projection='3d'); earth=Poly3DCollection(v[f],facecolors=plt.get_cmap('viridis')((heat-heat.min())/max(np.ptp(heat),1e-30)),edgecolors='none',alpha=.9);ax.add_collection3d(earth)
        for i,xyz in zip(idx,curves):
            seg=np.stack([xyz[:-1],xyz[1:]],axis=1); val=(power[i,:-1]+power[i,1:])/2; lc=Line3DCollection(seg,colors=cmap(norm(val)),linewidths=1.5,alpha=.9);ax.add_collection3d(lc)
        ax.set(xlim=(-3.4,3.4),ylim=(-3.4,3.4),zlim=(-2.1,2.1),title=title);ax.set_box_aspect((6.8,6.8,4.2));ax.view_init(17,36);ax.set_axis_off()
    fig.colorbar(plt.cm.ScalarMappable(norm=norm,cmap=cmap),ax=fig.axes,shrink=.68,label='Signed integrated ribbon power (normalized; + north → south)');fig.suptitle('Conditional dipole-ribbon transport at normalized ω = 1\n28 ribbons selected by largest change; shell color shows relative dissipation');fig.savefig(root/'flux_power.png',dpi=160);plt.close(fig)
    receipt=json.loads((root/'receipt.json').read_text());rows=receipt['sweep'];w=np.array([r['omega'] for r in rows]);fig,ax=plt.subplots(figsize=(9,5),layout='constrained')
    for t in ('base','variant'):
        for key in ('sheet_loss','line_loss'):
            ax.plot(w,[r[t][key] for r in rows],label=f'{t}: {key}',linestyle='-' if t=='base' else '--')
    ax.set(xlabel='Normalized angular frequency',ylabel='Normalized mean power',yscale='log',title='Frequency-dependent shell and flux-ribbon dissipation');ax.legend();ax.grid(alpha=.25);fig.savefig(root/'frequency_sweep.png',dpi=160);plt.close(fig)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);render(p.parse_args().root)
