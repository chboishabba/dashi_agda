"""Render reduced solved cavity fields and diagnose magnetic-axis annuli."""
import argparse,json
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.colors import TwoSlopeNorm
from mpl_toolkits.mplot3d.art3d import Poly3DCollection,Line3DCollection


def annulus(d,axis,lat,count):
    v,f=d['vertices'],d['faces']; tri=v[f]; cross=np.cross(tri[:,1]-tri[:,0],tri[:,2]-tri[:,0]); normal=cross/np.linalg.norm(cross,axis=1)[:,None]; offset=np.sum(normal*tri[:,0],axis=1)
    x=np.cross([0.,1.,0.],axis);x/=np.linalg.norm(x);y=np.cross(axis,x)
    t=np.arange(count)*2*np.pi/count; e=np.cos(t)[:,None]*x+np.sin(t)[:,None]*y; tangent=-np.sin(t)[:,None]*x+np.cos(t)[:,None]*y
    p=np.cos(np.radians(lat))*e+np.sin(np.radians(lat))*axis
    den=p@normal.T; radius=np.divide(offset,den,out=np.full_like(den,np.inf),where=den>1e-12); ix=radius.argmin(1); hit=p*radius[np.arange(count),ix,None]
    a=tri[ix]; A=np.stack((a[:,1]-a[:,0],a[:,2]-a[:,0]),axis=2); uv=np.linalg.solve(A.transpose(0,2,1)@A,A.transpose(0,2,1)@(hit-a[:,0])[...,None])[...,0]; weights=np.c_[1-uv.sum(1),uv]
    assert weights.min()>-1e-8
    V=np.sum(weights*d['V'][f[ix]],axis=1); k=np.sum(d['I'][ix]*tangent,axis=1); flux=(V*k.conj()).real
    def spectrum(q):
        m=np.fft.fftfreq(count)*count; w=abs(np.fft.fft(q))**2; w/=w.sum(); return dict(m0=float(w[0]),m1=float(w[np.isclose(abs(m),1)].sum()),m369=float(w[np.isin(np.rint(abs(m)).astype(int),[3,6,9])].sum()),other=float(w[abs(m)>9.01].sum()))
    return dict(lat=lat,samples=count,voltage=spectrum(V),azimuthal_current=spectrum(k),mean_signed_azimuthal_flux=float(flux.mean()),mean_absolute_azimuthal_flux=float(abs(flux).mean()))


def render(root,coefficients):
    a=np.load(root/'baseline.npz');b=np.load(root/'variant.npz');coeff=json.loads(Path(coefficients).read_text())['coeffs'];axis=-np.array([coeff[1],coeff[2],coeff[0]]);axis/=np.linalg.norm(axis)
    rows=[dict(state=tag,**annulus(d,axis,lat,n)) for tag,d in [('base',a),('variant',b)] for lat in (-60,-50,-35,35,50,60) for n in (360,720)]
    (root/'annuli.json').write_text(json.dumps(dict(scope='NORMALIZED_DIAGNOSTIC_NOT_EIGENMODES',axis=axis.tolist(),rows=rows),indent=2)+'\n')
    v,f=a['vertices'],a['faces']; p=a['power']; delta=b['power']-p; span=max(abs(p).max(),abs(delta).max()); pn=TwoSlopeNorm(vmin=-span,vcenter=0,vmax=span)
    h=a['interface'];dh=b['interface']-h; span=max(abs(h).max(),abs(dh).max());hn=TwoSlopeNorm(vmin=-span,vcenter=0,vmax=span)
    fig=plt.figure(figsize=(12,6),layout='constrained')
    for j,(title,heat,power) in enumerate([('Baseline',h,p),('Variant minus baseline',dh,delta)]):
        ax=fig.add_subplot(1,2,j+1,projection='3d'); ax.add_collection3d(Poly3DCollection(v[f],facecolors=plt.get_cmap('PiYG')(hn(heat)),edgecolors='none'))
        for line,z in zip(a['xyz'],power):
            seg=np.stack([line[:-1],line[1:]],axis=1);ax.add_collection3d(Line3DCollection(seg,colors=plt.get_cmap('RdBu_r')(pn((z[:-1]+z[1:])/2)),linewidths=1.5))
        ax.set(xlim=(-4,4),ylim=(-4,4),zlim=(-4,4),title=title);ax.set_box_aspect((1,1,1));ax.view_init(20,35);ax.set_axis_off()
    fig.colorbar(plt.cm.ScalarMappable(norm=hn,cmap='PiYG'),ax=fig.axes,shrink=.5,label='Signed cavity → sheet work density');fig.colorbar(plt.cm.ScalarMappable(norm=pn,cmap='RdBu_r'),ax=fig.axes[:2],shrink=.5,label='Signed integrated tube power');fig.suptitle('Coupled thin cavity / IGRF transport | normalized reference, not Earth power');fig.savefig(root/'wreath_transport.png',dpi=160);plt.close(fig)
    print(json.dumps([r for r in rows if r['lat']==50 and r['samples']==720],indent=2))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);p.add_argument('coefficients');a=p.parse_args();render(a.root,a.coefficients)
