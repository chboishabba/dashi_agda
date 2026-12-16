"""Actual Monster G_x0 source recognition for selected Leech actors.

Reuse the original pinned literal Golay/MOG alignment and real lift.
No source word is accepted merely because it has the correct order.
The intrinsic W word can be supplied or constructed from the actual xi lift.
"""
import argparse
import hashlib
import json
from pathlib import Path
from time import monotonic
from sympy import Matrix
from scripts.x369_actual_conway_real_lift import Alignment
from scripts.check_pleccative_mixed_glue_cube import P,Q
from scripts.check_pleccative_intrinsic_leech_ramification import numerator

def perm(p):
    return Matrix(24,24,lambda i,j:int(i==p[j]))

def run(alignment,sha,seconds=90,intrinsic_word=None,auto_intrinsic=False):
    from mmgroup import MM,AutPL
    assert 0<seconds<=90 and not (intrinsic_word and auto_intrinsic)
    deadline=monotonic()+seconds
    data=alignment.read_bytes()
    assert hashlib.sha256(data).hexdigest()==sha
    f=Alignment(json.loads(data))
    def checked(word,target):
        for candidate in (word,word**-1):
            if monotonic()>=deadline:raise TimeoutError('source recognition budget')
            # Actual quadratic-frame quotient and real sign recovery.
            R,receipt=f.real_lift(candidate,deadline)
            if R==target or R==-target:
                return candidate,dict(word=str(candidate),order=candidate.order(),
                    real_section_sign=int(R!=target),recognition=receipt)
        raise ValueError('actual source word does not match selected lattice actor')
    def permword(p):
        mapped=[f.p[p[f.inv[j]]] for j in range(24)]
        return MM(AutPL(0,mapped))
    p,pr=checked(permword(P),perm(P))
    q,qr=checked(permword(Q),perm(Q))
    # Do not assert an exact C6 lift merely from quotient commutation.
    # The actual words may carry additional central or extraspecial data.
    out=dict(status='actual_selected_coordinate_actor_recognition',
             alignment_sha256=sha,P=pr,Q=qr,
             exact_word_relations=dict(P_cube_identity=p**3==MM(),
                 Q_square_identity=q**2==MM(),PQ_commute=p*q==q*p),
             intrinsic_source_word_supplied=intrinsic_word is not None,
             intrinsic_source_word_recognized=False,
             full_Monster_intertwiner=False)
    if intrinsic_word:
        w,wr=checked(MM(intrinsic_word),numerator()/2)
        out.update(intrinsic_W=wr,intrinsic_source_word_recognized=True,
                   intrinsic_word_cube_identity=w**3==MM())
    if auto_intrinsic:
        from scripts.pleccative_intrinsic_xi_factor import source_candidate
        w,wr=source_candidate(f,deadline,checked)
        out.update(intrinsic_W=wr,intrinsic_source_word_constructed=True,
                   intrinsic_source_word_recognized=True,
                   intrinsic_word_cube_identity=w**3==MM(),
                   coordinate_intrinsic_word_commutation=dict(P=p*w==w*p,Q=q*w==w*q))
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--alignment',type=Path,required=True)
    p.add_argument('--alignment-sha256',required=True)
    p.add_argument('--seconds',type=float,default=90)
    p.add_argument('--intrinsic-word')
    p.add_argument('--auto-intrinsic',action='store_true')
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args()
    r=run(a.alignment,a.alignment_sha256,a.seconds,a.intrinsic_word,a.auto_intrinsic)
    a.output.parent.mkdir(parents=True,exist_ok=True)
    with a.output.open('x') as f:json.dump(r,f,indent=2);f.write('\n')
    print(r['status'])
