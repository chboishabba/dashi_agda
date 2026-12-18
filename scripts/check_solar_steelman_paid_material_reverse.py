"""Run exact material reverse-source work on original local trusted checkpoints.
Do not load untrusted pickle. Output original SHA identities and exact Q costs.
"""
import argparse,hashlib,json,pickle
from pathlib import Path
from solar_steelman_paid_material_damping_weld import orbit_cost,reverse_gain

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser()
    for k in ('metric','mediator','out'):p.add_argument('--'+k,required=True)
    p.add_argument('--gamma',default='1')
    p.add_argument('--extra-source-cap',default='0')
    x=p.parse_args()
    m=pickle.loads(Path(x.metric).read_bytes())
    a=pickle.loads(Path(x.mediator).read_bytes())
    z=orbit_cost(m,a,x.gamma)
    reverse=reverse_gain(z['kinetic_mean'],x.extra_source_cap)
    report=dict(classification='CONDITIONAL_MODIFIED_MODEL_NOT_ORIGINAL_SOURCE',
                original_geometry=dict(material_states=147,mediator_cells=48),
                kinetic_mean=str(z['kinetic_mean']),
                omega1=str(z['omega1']),omega2=str(z['omega2']),
                compensation=str(z['mandatory_extra_source_work']),
                hypothetical_gain=str(z['gain']),
                reverse_gamma_cap=str(reverse['gamma_cap']),
                zero_extra_source_requires_zero_gain=reverse['zero_source_requires_zero_gain'],
                input_sha256={'metric':sha(x.metric),'mediator':sha(x.mediator)},
                limitations=['Original orbit preservation assumes a NEW paid compensator +gamma H z_star(t)',
                             'Positive definite material H belongs to original normalized Whitney metric',
                             'The original natural incident/work is not increased by this algebraic construction',
                             'No local HF physical constitutive law, measurement, or closed delay stability is established'])
    out=Path(x.out);temp=out.with_suffix(out.suffix+'.tmp')
    temp.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');temp.replace(out)
    print('CONDITIONAL EXTRA SOURCE WORK',float(z['mandatory_extra_source_work']),
          'for gain',x.gamma,'status NOT PHYSICALLY ADMITTED',flush=True)
if __name__=='__main__':main()
