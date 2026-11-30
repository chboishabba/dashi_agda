"""Export only arithmetic inhabitants from the local normalized endpoint.

All input bounds must come from the independently replayed same model.
Outward dyadic rounding is explicit; generated Agda checks the rounded
return formula and tube margins, NOT the continuous analytic premises.
No kernel execution here and no physical admission.
"""
import argparse,hashlib,json
from pathlib import Path
from solar_steelman_history_residual import rational,round_up

def down(x,bits):
    return -round_up(-rational(x),bits)

def ratio(x):
    x=rational(x)
    if x<0:raise ValueError('negative gate scalar')
    return f'(ratio {x.numerator} {x.denominator-1})'

def list_expr(xs):
    return '('+' ∷ '.join([*map(ratio,xs),'[]'])+')'

def cap(profile,g,e,u):
    p=len(profile)-1
    return profile[-1]*g+g**p*e+(e+u)*g*sum(g**(p-1-j)*profile[j] for j in range(p))

def prepare(result,bits=48):
    if result.get('physical_admission') is not False or not 8<=bits<=4096:
        raise ValueError('normalized-only arithmetic export')
    lin=result['linear'];nom=result['nominal'];idx=result['indexed']
    if (nom.get('status'),nom.get('cells'),nom.get('faces'),nom.get('store_coefficients'))!=('EXACT_NOMINAL_HARMONIC_RESIDUAL',48,47,432):
        raise ValueError('original nominal coverage')
    if (idx.get('status'),idx.get('parts'),idx.get('faces'),idx.get('ambient'),idx.get('leaf'))!=('EXACT_ADDITIVE_INDEX_AND_TANGENCY',49,47,599,451):
        raise ValueError('original indexed coverage')
    if not lin['contracting'] or lin['status']!='CONDITIONAL_CONTRACTION':
        raise ValueError('no strict linear budget')
    b=lin['bounds'];p=list(map(rational,lin['power_profile']))
    g,e,u=map(rational,(b['return_norm'],b['output_error'],b['step_error']))
    if len(p)<2 or p[0]!=1 or min(p+[g,e,u])<0 or cap(p,g,e,u)!=rational(lin['bound']):
        raise ValueError('inconsistent exact return budget')
    if not result.get('trace_manifest'):raise ValueError('missing original trace identity')
    upper=lambda x:round_up(x,bits)
    profile=list(map(upper,p));g1,e1,u1=map(upper,(g,e,u))
    q=cap(profile,g1,e1,u1)
    if q>=1:raise ValueError('rounded linear margin refused; increase bits')
    data=dict(profile=profile,g=g1,e=e1,u=u1,cap=q,bits=bits)
    if 'tube' in result:
        t=result['tube']
        if not t['admitted']:raise ValueError('tube not admitted')
        rem=rational(t['remainder_lipschitz'])
        if rational(t['return_lipschitz'])!=rational(lin['bound'])+rem:
            raise ValueError('inconsistent tube Lipschitz budget')
        rem=upper(rem);rho=down(t['radius'],bits);R=upper(t['ambient_radius'])
        C=down(t['ambient_cap'],bits);bootstrap=down(t['bootstrap_margin'],bits);branch=down(t['branch_margin'],bits)
        if q+rem>=1 or min(rho,R,bootstrap,branch)<=0 or R>=C:
            raise ValueError('rounded tube margin refused; increase bits')
        data['tube']=(rem,rho,R,C,bootstrap,branch)
    return data

def render(data,digest):
    if len(digest)!=64 or any(c not in '0123456789abcdef' for c in digest):
        raise ValueError('sha256 digest required')
    p=data['profile']
    lines=['module SmithFilsingerHistoryLocalReceipt where','',
           'open import Agda.Builtin.Equality using (refl)',
           'open import Agda.Builtin.List using ([]; _∷_)',
           'open import DASHI.Physics.Motors.SmithFilsingerHistoryReturnBudgetExact','',
           '-- Local arithmetic gate only; exact endpoint JSON SHA256: '+digest,
           'budget : ReturnBudget',
           'budget = returnBudget '+list_expr(p[1:-1])+' '+ ' '.join(map(ratio,(p[-1],data['g'],data['e'],data['u']))),
           '','strict : StrictReturn "'+digest+'" budget','strict = strictReturn refl']
    if 'tube' in data:
        lines+=['','tube : TubeBudget','tube = tubeBudget '+' '.join(map(ratio,data['tube'])),
                '','strictNonlinear : StrictTube "'+digest+'" budget tube',
                'strictNonlinear = strictTube strict refl refl refl refl refl refl']
    return '\n'.join(lines)+'\n'

def export(endpoint,out,bits=48):
    raw=Path(endpoint).read_bytes();data=prepare(json.loads(raw),bits)
    digest=hashlib.sha256(raw).hexdigest();out=Path(out)
    if out.name!='SmithFilsingerHistoryLocalReceipt.agda':raise ValueError('match generated module filename')
    tmp=out.with_suffix('.tmp');tmp.write_text(render(data,digest));tmp.replace(out)
    return dict(status='ARITHMETIC_AGDA_SOURCE_ONLY',endpoint_sha256=digest,bits=bits,
                rounded_cap=str(data['cap']),tube='tube' in data)

def fixture():
    result=dict(physical_admission=False,trace_manifest=['fixture-not-original'],
        nominal=dict(status='EXACT_NOMINAL_HARMONIC_RESIDUAL',cells=48,faces=47,store_coefficients=432),
        indexed=dict(status='EXACT_ADDITIVE_INDEX_AND_TANGENCY',parts=49,faces=47,ambient=599,leaf=451),
        linear=dict(status='CONDITIONAL_CONTRACTION',contracting=True,power_profile=['1','1/4'],bound='1/4',
                    bounds=dict(return_norm='1',output_error='0',step_error='0')))
    z=prepare(result,16)
    assert z['cap']==rational('1/4') and 'strictReturn refl' in render(z,'a'*64)
    result['linear']['bound']='1/3'
    try:prepare(result,16)
    except ValueError:pass
    else:raise AssertionError('inconsistent bound admitted')
    print('PASS arithmetic export and inconsistent-cap refusal fixture')

def main():
    import sys
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser();p.add_argument('--endpoint');p.add_argument('--out');p.add_argument('--bits',type=int,default=48)
    a=p.parse_args()
    if a.endpoint is None and a.out is None:fixture();return
    if a.endpoint is None or a.out is None:p.error('both paths required')
    print(export(a.endpoint,a.out,a.bits),flush=True)
if __name__=='__main__':main()
