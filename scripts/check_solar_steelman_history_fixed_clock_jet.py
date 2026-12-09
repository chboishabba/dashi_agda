"""Replay original 451D prescribed-clock observability from TRUSTED local
48-cell coefficient/leaf/mediator pickles. Never unpickle outside your own run.
All arithmetic is exact modulo the chosen prime on rational polynomial centres.
"""
import argparse,hashlib,json,pickle
from pathlib import Path
import sympy as S
import numpy as np
from scipy.sparse import csr_matrix
from solar_steelman_history_modular_observability import rows,multiply,mod,original_port_observers
from solar_steelman_history_fixed_clock_jet import prescribed_clock_jets

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def run(matrix,leaf,mediator,prime=65537,max_order=65,slab=S.Rational(1,100)):
    paths=list(map(Path,(matrix,leaf,mediator)))
    if not all(path.is_file() for path in paths):raise ValueError('missing original local inputs')
    operators=pickle.loads(paths[0].read_bytes())
    state=pickle.loads(paths[1].read_bytes())
    a=pickle.loads(paths[2].read_bytes())
    A,e=operators[0];Q,L=state['Q'],state['L']
    if A.shape!=(599,599) or Q.shape!=(599,451) or L.shape!=(451,599) or len(a['models'])!=48:
        raise ValueError('not the original 48-cell/451-leaf family')
    if L*Q!=S.eye(451):raise ValueError('leaf left inverse failed')
    s=S.Symbol('s',real=True)
    qq,_=rows(Q,prime);ll,_=rows(L,prime)
    poly_degree=4
    groups=[[{} for _ in range(A.rows)] for _ in range(poly_degree+1)]
    for (i,j),v in A.todok().items():
        f=S.Poly(v,s,domain=S.QQ)
        if f.degree()>poly_degree:raise ValueError('unexpected polynomial degree')
        for k in range(max(0,int(f.degree()))+1):
            v=mod(f.nth(k),prime)
            if v:groups[k][i][j]=v
    coeff=[]
    for group in groups:
        B=multiply(ll,multiply(group,qq,prime),prime)
        ir=[];jc=[];val=[]
        for i,row in enumerate(B):
            for j,v in row.items():ir.append(i);jc.append(j);val.append(v)
        coeff.append(csr_matrix((np.array(val,dtype=np.int64),(ir,jc)),
                                shape=(451,451),dtype=np.int64))
    O=original_port_observers(a,Q,prime,include_rotor=True,include_material=False)
    obs=np.zeros((len(O),451),dtype=np.int64)
    for i,row in enumerate(O):
        for j,v in row.items():obs[i,j]=v
    slab=S.Rational(slab)
    if slab<=0:raise ValueError('positive slab width needed')
    z=prescribed_clock_jets(coeff,obs,prime,int(slab.p),int(slab.q),max_order)
    z.update(classification='PRESCRIBED_CLOCK_RATIONAL_POLYNOMIAL_CENTRE_ONLY',
             observer_rows=len(O),coefficient_degree=poly_degree,
             slab_width=str(slab),
             source_sha256={p.name:sha(p) for p in paths},
             matrix_error_bound=str(e))
    return z

def main():
    p=argparse.ArgumentParser()
    for flag in ('matrix','leaf','mediator','out'):p.add_argument('--'+flag,required=True)
    p.add_argument('--prime',type=int,default=65537)
    p.add_argument('--max-order',type=int,default=65)
    p.add_argument('--slab',default='1/100')
    args=p.parse_args()
    z=run(args.matrix,args.leaf,args.mediator,args.prime,args.max_order,args.slab)
    out=Path(args.out);tmp=out.with_suffix(out.suffix+'.tmp')
    tmp.write_text(json.dumps(z,indent=2,sort_keys=True)+'\n');tmp.replace(out)
    print(z['status'],z['rank'],'/',z['dimension'],'first full order',
          next((x[0] for x in z['progress'] if x[1]==z['dimension']),None),flush=True)
if __name__=='__main__':main()
