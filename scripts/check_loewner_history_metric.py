"""JMD/DASHI: continuous normalized-history tolerance certificate.
Original inverse certificates and directional readout; no exact equality
from a positive tolerance. Classical inverse differentiation and Lipschitz grids.
"""
from fractions import Fraction as Q


def inverse_constants(R,M):
    if not 0<=R<1 or M<0:raise ValueError('disk/target bound')
    m=(1-R)/(1+R)**3;H=(4+2*R)/(1-R)**4
    # g''=-h''(g)/(h'(g))^3, u'(r)=integral_0^1 t*g''(trw)*w^2 dt.
    # Each original directional coordinate is <=4-Lipschitz in Euclidean norm.
    return 2*M*M*H/m**3


def interval_distance(A,B):
    l,u=A;p,q=B
    if l>u or p>q:raise ValueError('invalid interval')
    return max(Q(0),l-q,p-u),max(u-p,q-l)


def sample_distance(left,right):
    if len(left)!=2 or len(right)!=2:raise ValueError('two original coordinates required')
    ds=[interval_distance(a,b) for a,b in zip(left,right)]
    return max(a for a,b in ds),max(b for a,b in ds)


def cover(sample,L,tolerance,budget=33):
    """Bound sup over [0,1] for every represented pair; sample may refuse.
    All sample intervals and cells are retained in the receipt.
    """
    if not isinstance(L,Q) or not isinstance(tolerance,Q) or L<0 or tolerance<0 or budget<2:
        raise ValueError('metric resource/tolerance admission')
    readings={};readouts={}
    def get(r):
        v=sample(r)
        if v is None:return False
        readouts[r]=v
        readings[r]=sample_distance(*v)
        return True
    if not get(Q(0)) or not get(Q(1)):
        return {'status':'unknown','reason':'sample admission','samples':readings,'readouts':readouts}
    while True:
        xs=sorted(readings)
        cells=[(max(readings[a][1],readings[b][1])+L*(b-a)/2,a,b) for a,b in zip(xs,xs[1:])]
        lower=max(x[0] for x in readings.values());upper=max(c[0] for c in cells)
        if lower>tolerance:status='distinct-at-tolerance'
        elif upper<=tolerance:status='within-tolerance'
        elif len(readings)>=budget:status='unknown'
        else:
            _,a,b=max(cells)
            if get((a+b)/2):continue
            status='unknown'
        return {'status':status,'lower':lower,'upper':upper,'samples':readings,'readouts':readouts,'cells':cells,'L':L,'tolerance':tolerance}


def compare_balls(A,h,left,right,tolerance,budget=33,epsilon=Q(1,2**32)):
    """A,h are the existing admitted coefficient producer for one source.
    No hidden point or exact equality oracle is required.
    """
    from check_loewner_chart_admission import Ball,normup,certify
    from check_loewner_constructive_consumer import refine_stage,directional_ball_interval,scale
    for w in (left,right):
        if not isinstance(w,Ball) or len(w.c)!=2 or any(not isinstance(x,Q) for x in w.c) or not isinstance(w.e,Q) or w.e<0:
            raise ValueError('rational chart balls required')
    if epsilon<=0:raise ValueError('positive inverse tolerance required')
    certs=[refine_stage(A,h,w,epsilon,certify) for w in (left,right)]
    if any(c is None for c in certs):return {'status':'unknown','reason':'initial inverse admission'}
    L=Q(0)
    for w,c in zip((left,right),certs):
        R=normup(c['center'],A.bits)+c['radius'];M=normup(w.c,A.bits)+w.e
        L+=inverse_constants(R,M)
    sample_certs={}
    def sample(r):
        out=[];evidence=[]
        for w,c in zip((left,right),certs):
            if r==0:center,radius=w.c,w.e;evidence.append(None)
            else:
                c=c if r==1 else refine_stage(A,h,Ball(scale(w.c,r),r*w.e),r*epsilon,certify,seed=scale(c['center'],r))
                if c is None:return None
                center,radius=scale(c['center'],1/r),c['radius']/r
                evidence.append(c)
            out.append(tuple(directional_ball_interval(center,radius,i,bits=A.bits) for i in (0,1)))
        sample_certs[r]=tuple(evidence)
        return tuple(out)
    receipt=cover(sample,L,tolerance,budget)
    receipt['initial_inverse_certificates']=certs
    receipt['sample_inverse_certificates']=sample_certs
    return receipt


def main():
    import sympy as S
    from check_loewner_chart_admission import Ball,chart_coefficients
    # Independent exact interval-cover controls, including a hidden interior peak.
    def exact(a,b):return ((a,a),(b,b))
    def peak(r):return exact(Q(0),Q(0)),exact(min(r,1-r),Q(0))
    assert cover(peak,Q(1),Q(1,4),2)['status']=='unknown'
    assert cover(peak,Q(1),Q(1,4),3)['status']=='distinct-at-tolerance'
    def same(r):return exact(r,Q(0)),exact(r,Q(0))
    assert cover(same,Q(2),Q(1,4),5)['status']=='within-tolerance'
    assert cover(lambda r:None,Q(1),Q(0),2)['status']=='unknown'
    # Actual original chart and original max observer, not a fitted curve.
    x=Ball((Q(1,128),Q(1,512)),Q(1,2**48));y=Ball((x.c[0],-x.c[1]),x.e)
    A,h=chart_coefficients([(S.S.One,S.S.One)],32,128)
    eq=compare_balls(A,h,x,y,Q(1,1000),budget=17)
    assert eq['status']=='within-tolerance',(eq['status'],eq.get('upper'))
    A,h=chart_coefficients([(S.I,S.S.One)],32,128)
    neq=compare_balls(A,h,x,y,Q(1,10**6),budget=17)
    assert neq['status']=='distinct-at-tolerance',(neq['status'],neq.get('lower'))
    assert neq['samples'][Q(0)][0]==0 and neq['samples'][Q(1)][0]>Q(1,10**6)
    assert compare_balls(A,h,x,y,Q(0),budget=2)['status']=='distinct-at-tolerance'
    print('PASS 4 finite-cover controls; original reflection tolerance and asymmetric separation, with late readout overlap')
if __name__=='__main__':main()
