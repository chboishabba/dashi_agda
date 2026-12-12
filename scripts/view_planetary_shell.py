"""Offline visualizer for normalized shell solver output; dipole lines analytical."""
import argparse
from pathlib import Path
import numpy as np
import plotly.graph_objects as go
from plotly.subplots import make_subplots


def viewer(path,out):
    d=np.load(path); v,f,c=d['vertices'],d['faces'],d['centers']
    fields=[('Current magnitude',np.linalg.norm(d['base_J'],axis=1),np.linalg.norm(d['variant_J'],axis=1)),('Electric field magnitude',np.linalg.norm(d['base_E'],axis=1),np.linalg.norm(d['variant_E'],axis=1)),('Pedersen dissipation',d['base_heat'],d['variant_heat']),('Hall current magnitude',np.linalg.norm(d['base_Jh'],axis=1),np.linalg.norm(d['variant_Jh'],axis=1)),('Potential',d['base_phi'],d['variant_phi']),('Boundary current density',d['base_incoming']/np.bincount(f.ravel(),weights=np.repeat(d['area']/3,3),minlength=len(v)),d['variant_incoming']/np.bincount(f.ravel(),weights=np.repeat(d['area']/3,3),minlength=len(v)))]
    fig=make_subplots(rows=1,cols=2,specs=[[{'type':'scene'},{'type':'scene'}]],subplot_titles=('Baseline shell','Variant minus baseline'))
    for i,(name,a,b) in enumerate(fields):
        for j,y in enumerate((a,b-a)):
            lim=max(np.max(np.abs(y)),1e-12); lo=-lim if j or np.min(y)<0 else 0
            fig.add_trace(go.Mesh3d(x=v[:,0],y=v[:,1],z=v[:,2],i=f[:,0],j=f[:,1],k=f[:,2],intensity=y,intensitymode='cell' if len(y)==len(f) else 'vertex',colorscale='RdBu_r' if lo<0 else 'Viridis',cmin=lo,cmax=lim,colorbar=dict(x=.45 if j==0 else 1.02,len=.45,title='Normalized'),name=name,visible=i==0,showscale=True),row=1,col=j+1)
    nfield=len(fig.data)
    for j in (1,2):
        for L in (1.5,2.5,4.):
            xyz=[]
            th=np.linspace(np.arcsin(np.sqrt(1/L)),np.pi-np.arcsin(np.sqrt(1/L)),100); r=L*np.sin(th)**2
            for lon in np.linspace(0,2*np.pi,9,endpoint=False):
                xyz.extend(np.c_[r*np.sin(th)*np.cos(lon),r*np.sin(th)*np.sin(lon),r*np.cos(th)].tolist()+[[np.nan]*3])
            x=np.array(xyz); fig.add_trace(go.Scatter3d(x=x[:,0],y=x[:,1],z=x[:,2],mode='lines',line=dict(width=2,color='rgba(130,170,210,0.35)'),name=f'Analytic L={L}',showlegend=j==1,visible='legendonly'),row=1,col=j)
        a=d['base_J'] if j==1 else d['variant_J']-d['base_J']; idx=np.arange(0,len(c),24); p=c[idx]*1.045
        fig.add_trace(go.Cone(x=p[:,0],y=p[:,1],z=p[:,2],u=a[idx,0],v=a[idx,1],w=a[idx,2],sizemode='scaled',sizeref=.18,showscale=False,colorscale='Cividis',name='Sheet current vectors',visible=True),row=1,col=j)
    buttons=[]
    for i,(name,_,_) in enumerate(fields):
        buttons.append(dict(label=name,method='restyle',args=[{'visible':[k in (2*i,2*i+1) for k in range(nfield)]},list(range(nfield))]))
    scene=dict(aspectmode='data',xaxis=dict(visible=False),yaxis=dict(visible=False),zaxis=dict(visible=False),camera=dict(eye=dict(x=1.5,y=1.5,z=1.3)))
    fig.update_layout(title='Normalized planetary shell solve — not measured Earth fields',scene=scene,scene2=scene,updatemenus=[dict(buttons=buttons,x=.01,y=1.09)],height=720,margin=dict(l=0,r=30,t=100,b=30),legend=dict(orientation='h',y=-.08))
    fig.write_html(out,include_plotlyjs=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('input',type=Path); p.add_argument('output',type=Path); a=p.parse_args(); viewer(a.input,a.output)
