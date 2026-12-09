"""Independent quadrature controls; abstract terminal projection, not a device."""
import argparse,json
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss
from solar_earth_p0_integrated_trace import basis,modes,samples,magnetic,radial
from factored_terminal import wave_terminal


def gram(lmax):
    n=len(modes(lmax)); G=np.zeros((n,n)); z,w=leggauss(lmax+3); k=4*lmax+4
    for s,a in zip(z,w):
        for p in (np.arange(k)+.5)*2*np.pi/k:
            x=np.array([np.sqrt(1-s*s)*np.cos(p),np.sqrt(1-s*s)*np.sin(p),s]); B=basis(x,lmax)
            G+=a*2*np.pi/k*(B.T@B)
    return float(np.linalg.norm(G-np.eye(n)))


def terminal(Y,table):
    n=len(Y); A,_=radial(table,3,7.83,125.); A[-n:,-n:]+=Y; H=(A+A.conj().T)/2
    P=np.zeros((3*n,2));P[0,0]=P[2*n,1]=1.;a=np.array([[1.],[.3j]])
    B=np.eye(3*n)[:,-n:]; t=wave_terminal(A+P@P.T,B,H,P,a)
    assert t['status']=='FACTORED_CONDITIONAL'
    assert abs(t['candidate_work']-t['projected_work'])<1e-9 and t['candidate_work']<=t['source_cap']+1e-9
    return {k:t[k] for k in ('candidate_work','projected_work','source_cap','numerical_rank','rank_certified','factor_residual','terminal_residual','source_residual')}


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('profile',type=Path);p.add_argument('root',type=Path);a=p.parse_args();v=json.loads(a.input.read_text());coeff=v['coeffs'] if isinstance(v,dict) else v;table=np.loadtxt(a.profile,delimiter=',',skiprows=1)
    err=gram(3);assert err<1e-12; r=dict(scope='REFERENCE_QUADRATURE_AND_ABSTRACT_TERMINAL',basis_gram_error=err,rows=[],physical_admission=False)
    def save(): (a.root/'independent.json').write_text(json.dumps(r,indent=2)+'\n')
    for nlat,nlon,seg,base in [(6,24,96,144),(6,24,192,None),(12,96,96,576),(24,48,96,576)]:
        Y,_=magnetic(samples(coeff,nlat,nlon,seg),3,1.)
        old=np.load(a.root/f'fields_{base}.npz')['Y'] if base else previous
        row=dict(nlat=nlat,nlon=nlon,segments=seg,relative_change=float(np.linalg.norm(Y-old)/np.linalg.norm(Y)),terminal=terminal(Y,table));r['rows'].append(row);previous=Y;save();print(json.dumps(row),flush=True)
    r['original_finest_terminal']=terminal(np.load(a.root/'fields_576.npz')['Y'],table);save()
if __name__=='__main__':main()
