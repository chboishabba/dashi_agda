"""Vector spherical harmonic fit of computed sheet fields, not eigenmode identification."""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.special import sph_harm_y


def fit(centers,area,field,lmax=9):
    n=centers; theta=np.arccos(np.clip(n[:,2],-1,1)); phi=np.arctan2(n[:,1],n[:,0]); st=np.sin(theta)
    if np.any(st<1e-12): raise ValueError('pole quadrature requires another chart')
    et=np.c_[np.cos(theta)*np.cos(phi),np.cos(theta)*np.sin(phi),-st]; ep=np.c_[-np.sin(phi),np.cos(phi),np.zeros(len(phi))]
    cols=[]; tags=[]
    for l in range(1,lmax+1):
        for m in range(l+1):
            _,dy=sph_harm_y(l,m,theta,phi,diff_n=1)
            g=(dy[:,0,None]*et+(dy[:,1]/st)[:,None]*ep)/np.sqrt(l*(l+1))
            for part in ('real','imag') if m else ('real',):
                p=getattr(g,part)*np.sqrt(2 if m else 1)
                cols.extend([p,np.cross(n,p)]); tags.extend([(l,m,'poloidal'),(l,m,'toroidal')])
    X=np.stack(cols,axis=-1); w=np.sqrt(area)[:,None,None]; A=(w*X).reshape(-1,len(tags)); tangent=field-(field*n).sum(1)[:,None]*n
    y=(np.sqrt(area)[:,None]*tangent).ravel(); coef,_,rank,_=np.linalg.lstsq(A,y,rcond=None)
    powers=coef**2; total=powers.sum()
    fraction=lambda select:float(powers[[select(t) for t in tags]].sum()/total) if total>0 else 0.
    return dict(lmax=lmax,rank=int(rank),columns=len(tags),relative_residual=float(np.linalg.norm(A@coef-y)/max(np.linalg.norm(y),1e-300)),coefficient_norm2=float(total),poloidal=fraction(lambda t:t[2]=='poloidal'),toroidal=fraction(lambda t:t[2]=='toroidal'),azimuthal={str(m):fraction(lambda t:t[1]==m) for m in range(lmax+1)},exact_369=fraction(lambda t:t[1] in (3,6,9)),c3_invariant=fraction(lambda t:t[1]%3==0))


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);args=p.parse_args();d=np.load(args.input);c=d['centers'];a=d['area']
    result={'scope':'NORMALIZED_FIELD_FIT_NOT_EARTH_EIGENMODES','basis':'real vector spherical harmonics; planar face quadrature projected tangentially','fields':{}}
    for key in ('E','J','Jp','Jh'):
        for tag,z in [('base',d['base_'+key]),('variant',d['variant_'+key]),('delta',d['variant_'+key]-d['base_'+key])]:
            result['fields'][tag+'_'+key]=fit(c,a,z)
    args.output.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:{x:y[x] for x in ('relative_residual','poloidal','toroidal','exact_369','c3_invariant')} for k,y in result['fields'].items()},indent=2))

if __name__=='__main__':main()
