"""Bounded original marked acquisition on disclosed unit-one diagnostic.
No substitution of these constants for AP199's actual signed periods.
"""
from pathlib import Path
from time import monotonic
from hashlib import sha256
import json
from check_monic_fm_fibres import Mixed,diff
from check_monic_fm_grade_pushforward import GradeMixed


def run(M=125,G=25,h=5,rounds=3,rows=8,checkpoint=None,phase_tail=False,odd_witness=False,midpoint_odd=False,tensor_phase=False,packet_persistent=False,direct_packet=False,adaptive_packet=False,batch_mixed=False):
    t=monotonic();X=Mixed(M,G,h)
    if adaptive_packet:direct_packet=packet_persistent=tensor_phase=batch_mixed=True
    if batch_mixed:tensor_phase=True
    if direct_packet:packet_persistent=tensor_phase=True
    if packet_persistent:midpoint_odd=True
    if tensor_phase:midpoint_odd=True
    if midpoint_odd:
        from check_monic_fm_midpoint import odd_receiver
        Y=odd_receiver(X,tensor_phase=tensor_phase,packet_persistent=packet_persistent,direct_packet=direct_packet,adaptive_packet=adaptive_packet,batch_mixed=batch_mixed)
    elif phase_tail:
        from check_monic_fm_log_phase import PhaseMixed
        Y=PhaseMixed(X)
    else:Y=GradeMixed(X)
    files=['check_monic_fm_'+s+'.py' for s in ('bar','fibres','pullback','carry_packets','grade_pushforward','acquire','persistent')]
    if phase_tail or midpoint_odd:files.append("check_monic_fm_log_phase.py")
    if midpoint_odd:files.append("check_monic_fm_midpoint.py")
    if tensor_phase:files.extend(('check_monic_fm_phase_tensor.py','check_monic_fm_phase_transport.py','check_monic_fm_face_tensor.py'))
    if packet_persistent:files.extend(('check_monic_fm_packet_persistent.py','check_monic_fm_packet_residual.py'))
    if direct_packet:files.append('check_monic_fm_direct_packet.py')
    if adaptive_packet:files.append('check_monic_fm_adaptive.py')
    if batch_mixed:files.append('check_monic_fm_mixed_batch.py')
    if odd_witness:files.append('check_monic_fm_odd_witness.py')
    identity=sha256(repr((M,G,h,32,tuple((s,sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()) for s in files))).encode()).hexdigest()
    mark=X.H.primitive_candidate(h,32)
    assert mark and not diff(X.H,h,mark)
    print('marked terms',len(mark),'reduced rhs terms',len(Y.rhs(mark)),flush=True)
    out=Y.solve(mark,max_rows=rows,max_rounds=rounds,max_nnz=20000,seed_rows=1,batch=2,checkpoint=checkpoint,identity=identity)
    if odd_witness and out['status']=='MEMBER':
        from check_monic_fm_odd_witness import odd_original_witness
        out['odd_original_witness']=odd_original_witness(X,mark,out['original_witness'])
    summary={k:v for k,v in out.items() if k in ('status','rounds','rows','columns','pivot_terms','elimination_ops','reason','mark_pair','packet_blocks_built','self_blocks_built','fallback_blocks_built','packet_profile','direct_families','fallback_families','adaptive_profile','batch_profile')}
    summary.update(seconds=round(monotonic()-t,3),original_witness_terms=len(out.get('original_witness',{})),original_certificate_terms=len(out.get('original_certificate',{})))
    print(json.dumps(summary,sort_keys=True),flush=True)
    return out
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--rounds',type=int,default=3);p.add_argument('--rows',type=int,default=8);p.add_argument('--checkpoint',default=None)
    p.add_argument('--phase-tail',action='store_true')
    p.add_argument('--odd-witness',action='store_true')
    p.add_argument('--midpoint-odd',action='store_true')
    p.add_argument('--tensor-phase',action='store_true')
    p.add_argument('--packet-persistent',action='store_true')
    p.add_argument('--direct-packet',action='store_true')
    p.add_argument('--adaptive-packet',action='store_true')
    p.add_argument('--batch-mixed',action='store_true')
    a=p.parse_args();run(rounds=a.rounds,rows=a.rows,checkpoint=a.checkpoint,phase_tail=a.phase_tail,odd_witness=a.odd_witness,midpoint_odd=a.midpoint_odd,tensor_phase=a.tensor_phase,packet_persistent=a.packet_persistent,direct_packet=a.direct_packet,adaptive_packet=a.adaptive_packet,batch_mixed=a.batch_mixed)
