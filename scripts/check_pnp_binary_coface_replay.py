#!/usr/bin/env python3
"""Binary complement and primal chart replay on original terminal C fixtures."""
import argparse,json
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from check_pnp_affine_normal_components import canon,simplify,satisfies,Budget,Exhausted
from check_pnp_adaptive_signed_escape import add,point
from check_pnp_signed_moment_filter import coface_reduce,ternary_pair_point
from check_pnp_reachable_terminal import gate_fixture

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--receipt',type=Path,default=Path('pnp_binary_coface_local.json'))
    args=ap.parse_args()
    n=10;psi={():Q(1),((64,1),(32,1),(16,0)):Q(-1),((48,0),):Q(-1),((32,0),(16,1)):Q(-1)}
    z=coface_reduce(n,psi,Budget(300000))
    assert z=={((64,0),(32,1),(16,0)):Q(1)}
    assert all(point(psi,x)==point(z,x) for x in range(1<<n))
    rng=Random(81);checks=saved=0
    for n in range(1,8):
        for _ in range(70):
            H=canon((rng.randrange(1<<n),rng.randrange(2)) for j in range(rng.randrange(n)))
            if H is None:continue
            a=rng.randrange(1,1<<n);A=canon(H+((a,rng.randrange(2)),))
            if A is None or len(A)!=len(H)+1:continue
            c=Q(rng.choice([-3,-2,-1,1,2,3]),rng.randrange(1,5));psi={H:c,A:-c}
            for j in range(5):add(psi,canon((rng.randrange(1<<n),rng.randrange(2)) for k in range(rng.randrange(n+1))),Q(rng.randrange(-2,3),3))
            z=coface_reduce(n,psi,Budget(1000000));assert len(z)<=len(psi)
            for x in range(1<<n):assert point(psi,x)==point(z,x);checks+=1
            saved+=len(psi)-len(z)
    assert checks==13748 and saved==327
    rows=[]
    def checkpoint():
        tmp=args.receipt.with_suffix('.tmp')
        tmp.write_text(json.dumps({'point_checks':checks,'slots_saved':saved,'routes':rows},indent=2)+'\n')
        tmp.replace(args.receipt)
    checkpoint()
    for ni,s in ((2,1),(3,1),(2,2)):
        n,F,p,target=gate_fixture(ni,s)
        for reduced in (False,True):
            A=Budget(2000000);H=simplify(F,A) if reduced else F
            for width in (4,8):
                B=Budget(300000);events=[];q=None;status='UNKNOWN'
                try:
                    q=ternary_pair_point(n,H,B,width,True,lambda *e:events.append(e))
                    if q is not None:assert satisfies(q[0],(),F);status='WITNESS'
                    elif events and events[-1][0]=='width_refusal':status='WIDTH'
                except Exhausted:status='BUDGET'
                stages=[e for e in events if e[0]=='stage']
                assert all(point(e[2],p)==1 and len(e[2])<=width for e in stages)
                assert all(a[3]<=b[3] for a,b in zip(stages,stages[1:]))
                row={'input_bits':ni,'gates':s,'reduced':reduced,'width':width,'status':status,'stages':len(stages),'source_work':sum(A.stats.values()),'correction_work':sum(B.stats.values()),'witness':None if q is None else q[0],'primal_admission':B.stats['ternary_primal_admission']}
                rows.append(row);checkpoint();print(row,flush=True)
                if ni==2 and s==1:assert status=='WITNESS'
                if reduced and ni==3 and s==1:assert status=='WITNESS' and (width!=4 or row['primal_admission']==1)
    print('binary coface replay complete',flush=True)

if __name__=='__main__':main()
