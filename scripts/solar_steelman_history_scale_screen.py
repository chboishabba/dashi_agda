"""Fixed-scale reverse screening on the original phase bank.

One set of exact scale-free coupling majorants; every candidate is a
single fixed norm on the entire causal history propagation. This ranks
coarse sufficient growth bounds, not actual spectra or contraction.
"""
import sympy as S
from solar_steelman_history_energy_bridge import rational
from solar_steelman_history_polynomial_defect import bernstein_bound
from solar_steelman_history_harmonic_enclosure import s

def penalty(prefactor):
    # log(prefactor) <= ceil(log2(prefactor)), since log(2)<1.
    x=rational(prefactor)
    if x<1:raise ValueError('prefactor below one')
    p,q=map(int,x.as_numer_denom())
    k=max(0,p.bit_length()-q.bit_length())
    while q*(1<<k)<p:k+=1
    return S.Integer(k)

def compare(rows,scales,base_up,base_down):
    """rows=(lo,hi,core_from_tail,tail_mu,tail_from_core,Aerror,
              Bcore,Btail,Berror,Ccore,Ctail,Cerror,ratio_norm).
    Scale-free coefficients use scale one and a checked original P.
    """
    rows=[tuple(map(rational,row)) for row in rows]
    if not rows or rows[0][0]!=0:raise ValueError('missing phase coverage')
    base_up,base_down=map(rational,(base_up,base_down))
    if min(base_up,base_down)<=0:raise ValueError('invalid metric transfers')
    rmax=max(row[-1] for row in rows);out=[]
    for scale in sorted(set(map(rational,scales))):
        if scale<=0:raise ValueError('positive fixed scale required')
        up=max(1,scale*base_up);down=max(1,base_down/scale)
        exponent=S.S.Zero;prev=S.S.Zero
        for j,row in enumerate(rows):
            lo,hi,ct,mt,tc,ea,bc,bt,eb,cc,ctail,ec,r=row
            if lo!=prev or hi<=lo or min(ct,tc,ea,bc,bt,eb,cc,ctail,ec,r)<0:
                raise ValueError('bad phase majorants')
            prev=hi
            mu=max(scale*ct,mt+tc/scale)+up*down*ea
            b=max(scale*bc,bt)+up*eb;c=max(scale*cc,ctail)+up*ec
            # Canonical delay-width partition, including its final
            # partial slab. Prehistory is already a ratio coordinate.
            r1=1 if j<1 else max(1,down*rows[j-1][-1])
            r2=1 if j<2 else max(1,down*rows[j-2][-1])
            exponent+=(hi-lo)*(max(0,mu)+b*r1+c*r2)
        prefactor=up*down*max(1,rmax)
        score=exponent+penalty(prefactor)
        out.append(dict(scale=scale,exponent=exponent,prefactor=prefactor,
                        log_upper=score,up=up,down=down))
    if not out:raise ValueError('no candidates')
    out.sort(key=lambda z:(z['log_upper'],z['prefactor'],z['scale']))
    return dict(status='COARSE_FIXED_NORM_SCREEN_ONLY',selected=out[0]['scale'],candidates=out)

def screen(bank,metric,scales,cache=None,progress=None):
    if metric.scale!=1:raise ValueError('scale-one carrier required')
    rows=[]
    for j in range(bank.count):
        lo,hi=bank.boundaries[j:j+2]
        if lo!=j*bank.step or hi!=min(lo+bank.step,bank.T):
            raise ValueError('noncanonical phase grid')
        def build():
            (A,ea),(B,eb),(C,ec),(R,er)=bank.slab(j)
            ct,mt,tc=metric.couplings(A)
            bc,bt=metric.input_components(B);cc,ctail=metric.input_components(C)
            rr=bernstein_bound(R,s)+er
            return list(map(str,(lo,hi,ct,mt,tc,ea,bc,bt,eb,cc,ctail,ec,rr)))
        row=build() if cache is None else cache('scale-terms-'+str(j),build)
        if tuple(map(rational,row[:2]))!=(lo,hi):raise ValueError('cached phase mismatch')
        rows.append(row)
        if progress:progress(j+1,bank.count)
    return compare(rows,scales,metric.core_gain([S.S.One]*metric.n),max(metric.dual))

def fixture():
    # Competing coupling gains scale as s and 1/s. A fixed scale is
    # selected over the whole partition, not independently per slab.
    rows=[(j,j+1,4,0,1,0,0,0,0,0,0,0,1) for j in range(3)]
    z=compare(rows,[S.Rational(1,4),S.Rational(1,2),1,2],1,1)
    assert z['selected']==S.Rational(1,2)
    assert penalty(1)==0 and penalty(2)==1 and penalty(S.Rational(9,4))==2
    try:compare(rows,[0],1,1)
    except ValueError:pass
    else:raise AssertionError('zero scale admitted')
    print('PASS fixed-scale coupling screen and exact log penalty controls')
if __name__=='__main__':fixture()
