"""Reproducible checkpointed finite-field observation screen.
Only load trusted locally generated pickle files; never unpickle downloads.
No delayed/physical stability promotion from a modular rank.
"""
import argparse,hashlib,json,pickle
from pathlib import Path
import sympy as S
from solar_steelman_history_modular_observability import projected,observe,original_port_observers,transported_word_rank

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def run(metric,mediator,leaf,matrix,prime=65537,material=False,rotor=True,limit=80,mixed=False):
    paths=list(map(Path,(metric,mediator,leaf,matrix)))
    if not all(p.exists() for p in paths):raise FileNotFoundError('missing original checkpoint')
    m,a,z,f=[pickle.loads(p.read_bytes()) for p in paths]
    Q,L=z['Q'],z['L'];A=f[0][0]
    if len(a['models'])!=48 or Q.shape!=(599,451) or L.shape!=(451,599) or A.shape!=(599,599):
        raise ValueError('wrong model family or incomplete leaf')
    if m['d']['M'].rows+m['d']['N'].rows+m['H'].rows!=323:
        raise ValueError('original core geometry differs')
    if L*Q!=S.eye(Q.cols):raise ValueError('unauthenticated leaf inverse')
    s=S.Symbol('s',real=True)
    AL=projected(A,Q,L,prime,s=s,t=0)
    obs=original_port_observers(a,Q,prime,include_rotor=rotor,include_material=material)
    if mixed:
        samples=[projected(A,Q,L,prime,s=s,t=v)
                 for v in (S.Integer(0),S.Rational(1,2),S.Integer(1))]
        result=transported_word_rank(samples,obs,prime,max_steps=limit)
    else:
        result=observe(AL,obs,prime,max_steps=limit)
    result.update(ambient_dim=599,leaf_dim=451,cell_count=48,
        source_sha256={str(p.name):sha(p) for p in paths},
        observer_class='ports+rotor+material' if material else
          'ports+rotor' if rotor else 'ports_only',
        acceptance='FROZEN_RATIONAL_CENTRE_MODULAR_RANK_DIAGNOSTIC_ONLY',
        caveat='Mixed words are algebraic products of selected rational centre operators, NOT verified coefficients of the actual fixed-clock Peano-Baker series or delayed return.')
    return result

def main():
    p=argparse.ArgumentParser()
    for name in ('metric','mediator','leaf','matrix','out'):p.add_argument('--'+name,required=True)
    p.add_argument('--prime',type=int,default=65537)
    p.add_argument('--max-steps',type=int,default=80)
    p.add_argument('--material',action='store_true')
    p.add_argument('--mixed',action='store_true')
    p.add_argument('--no-rotor',action='store_true')
    a=p.parse_args()
    z=run(a.metric,a.mediator,a.leaf,a.matrix,a.prime,a.material,not a.no_rotor,a.max_steps,a.mixed)
    out=Path(a.out);tmp=out.with_suffix(out.suffix+'.tmp')
    tmp.write_text(json.dumps(z,indent=2,sort_keys=True)+'\n')
    tmp.replace(out)
    rank=z['rank'] if 'rank' in z else z['ranks'][-1]
    print('RANK SCREEN',rank,'/',z['dimension'],z['observer_class'],
          'prime',z['prime'],z['status'],flush=True)
if __name__=='__main__':main()
