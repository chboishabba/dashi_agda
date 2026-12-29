# Strict demand-branching control and mutation of an actual common-payment proof.
import copy,json,random
from check_pnp_bidi_demand_meet_20261215 import bits,ids,inventory,solve,replay,controls
from check_pnp_bidi_star_controls_20261215 import all_covers
C=[[5,8,9],[0,3,7],[1,11,0],[1,5,6],[7,9,10],[7,3,6],[11,10,7],[2,10,4],[8,6,1],[7,6,8],[9,5,8],[1,5,0],[10,11,6],[11,9,7],[6,2,10],[9,6,8],[10,0,2],[4,5,7],[0,7,3],[1,7,6],[2,8,9],[3,9,8],[2,4,3],[11,8,0]]
def strict():
    covers,_=all_covers(C,12);assert len(covers)==5 and all({2,22}&w for w in covers)
    E=inventory(C,12,[],[])+[(0,bits([2,22]))];B=list(range(len(C)));z=solve(C,12,B,E,mode='demand');v=replay(C,12,B,E,z);assert z['status']=='WITNESS' and z['T']['demandBranches']==1
    # Every retained subset uses the same certified source-global requirement.
    rng=random.Random(1597);cases=0;branches=0
    for _ in range(300):
        b=[j for j in B if rng.randrange(5)];w=solve(C,12,b,E,mode='demand',cap=10000,seconds=2);replay(C,12,b,E,w);assert w['status']==('WITNESS' if any(q<=set(b) for q in covers) else 'REFUSED');cases+=1;branches+=w['T']['demandBranches']
    return dict(covers=len(covers),strictBranches=z['T']['demandBranches'],witness=z['witness'],restrictedChecks=cases,restrictedBranches=branches)
if __name__=='__main__':print(json.dumps(dict(strict=strict(),controls=controls())))
