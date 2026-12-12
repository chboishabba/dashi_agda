"""Exact existing 48-cell positive Fourier-store floor acceptance.
Reads original generated mediator checkpoint from trusted local execution only.
Uniform S_i(theta)>=1 was ALREADY built into the native source primitives;
this does not prove nonlinear stability of perturbed store coordinates.
"""
import argparse,hashlib,json,pickle,time
from pathlib import Path
import sympy as S

def verify(mediator):
    a=pickle.loads(Path(mediator).read_bytes())
    if len(a['models'])!=48:raise ValueError('original 48-cell model required')
    for k,(_,_,c) in enumerate(a['models']):
        if any(S.expand(c[-j]-S.conjugate(c[j]))!=0 for j in range(1,5)):
            raise ValueError('missing real Fourier symmetry at cell '+str(k))
        floor=S.expand(c[0]-2*sum(abs(S.re(c[j]))+abs(S.im(c[j])) for j in range(1,5)))
        if S.simplify(floor-1)!=0:raise ValueError('unit floor mismatch at cell '+str(k))
    return dict(status='EXACT_PERIODIC_POSITIVE_STORE_FLOOR',cells=48,
                each_store_floor='1',original_sha256=hashlib.sha256(Path(mediator).read_bytes()).hexdigest(),
                remaining='perturbation-to-energy coordinate radius and quadratic nonlinear return, not unperturbed store positivity')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--mediator',required=True);p.add_argument('--out',required=True)
    x=p.parse_args();start=time.monotonic()
    z=verify(x.mediator);z['seconds']=round(time.monotonic()-start,3)
    out=Path(x.out);tmp=out.with_suffix(out.suffix+'.tmp')
    tmp.write_text(json.dumps(z,indent=2,sort_keys=True)+'\n');tmp.replace(out)
    print('PASS exact 48/48 periodic Fourier store floors >=1',flush=True)
if __name__=='__main__':main()
