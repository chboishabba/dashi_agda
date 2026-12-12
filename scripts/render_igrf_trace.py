"""Plot selected main-field traces and aligned dipole from identical seeds."""
import argparse,json
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt

def render(source,out):
    d=json.loads(Path(source).read_text());R=d['shell_radius_RE'];cap=d['cap_radius_RE'];rows=[x for x in d['rows'] if x['lat'] in (50,60) and x['lon'] in (0,270)]
    fig=plt.figure(figsize=(12,6),layout='constrained'); t,p=np.meshgrid(np.linspace(0,np.pi,40),np.linspace(0,2*np.pi,80));xyz=[R*np.sin(t)*np.cos(p),R*np.sin(t)*np.sin(p),R*np.cos(t)]
    for j,title in enumerate(['Aligned dipole reference','IGRF13 internal main field']):
        ax=fig.add_subplot(1,2,j+1,projection='3d');ax.plot_surface(*xyz,alpha=.35,linewidth=0)
        for k,row in enumerate(rows):
            a=np.radians(row['lat']); lon=np.radians(row['lon']);L=R/np.cos(a)**2
            if j==0:
                th=np.linspace(np.pi/2-a,np.pi/2+a,400);r=L*np.sin(th)**2
                if np.max(r)>cap:
                    end=np.flatnonzero(r>cap)[0];th=th[:end];r=r[:end]
                z=np.c_[r*np.sin(th)*np.cos(lon),r*np.sin(th)*np.sin(lon),r*np.cos(th)]
            else:z=np.asarray(row['points'])
            ax.plot(*z.T,label=f"{row['lat']}° N, {row['lon']}° E",linewidth=2);ax.scatter(*z[0],s=16);ax.scatter(*z[-1],s=20,marker='x')
        ax.set(xlim=(-4,4),ylim=(-4,4),zlim=(-4,4),xlabel='X / RE',ylabel='Y / RE',zlabel='Z / RE',title=title);ax.set_box_aspect((1,1,1));ax.view_init(19,35)
    fig.axes[1].legend(loc='upper right',fontsize=8);fig.suptitle('2017 reference main-field geometry | four identical geocentric seeds\nTraces terminate at the 150 km reference shell or 4 RE cap; not external magnetosphere')
    fig.savefig(out,dpi=155);plt.close(fig)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('out');a=p.parse_args();render(a.source,a.out)
