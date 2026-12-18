"""Conditional ELF matched-power screens; reported peaks are not band caps."""
from fractions import Fraction as Q


def moment(bands):
    """One-sided PSD envelope in T^2/Hz; disjoint bands, sum of components."""
    total=Q(0); end=Q(0)
    for lo,hi,psd in bands:
        lo,hi,psd=map(Q,(lo,hi,psd))
        if lo<end or hi<=lo or psd<0:
            raise ValueError('invalid or overlapping spectral support')
        total+=psd*(hi**3-lo**3)/3
        end=hi
    return total


def air_cap(radius,volume,rho,bands):
    a,v,r=map(Q,(radius,volume,rho))
    if min(a,v,r)<=0: raise ValueError('positive resource parameters')
    # pi < 22/7, deliberately outward rational bound.
    return Q(22,7)**2*a*a*v*moment(bands)/(4*r)


def calibrated_cap(slope,resistance,bands):
    # Open-circuit amplitude gain <= slope*f, Re Z >= resistance.
    k,r=map(Q,(slope,resistance))
    if k<0 or r<=0: raise ValueError('transfer and resistance bounds')
    return k*k*moment(bands)/(4*r)


def selftest():
    from itertools import product
    count=0
    for a,v,r,lo,width,p in product((1,2),(1,3),(1,2),(0,7),(1,2),(0,1)):
        bands=[(lo,lo+width,p)]
        m=moment(bands)
        assert m==Q(p,3)*((lo+width)**3-lo**3)
        assert moment([(lo,Q(lo)+Q(width,2),p),(Q(lo)+Q(width,2),lo+width,p)])==m
        assert air_cap(a,v,r,bands)==Q(22,7)**2*a*a*v*m/(4*r)
        assert calibrated_cap(a,r,bands)==a*a*m/(4*r)
        count+=1
    for bands in ([(0,1,-1)],[(2,1,1)],[(0,2,1),(1,3,1)]):
        try: moment(bands)
        except ValueError: count+=1
        else: raise AssertionError('invalid envelope admitted')
    print('PASS',count,'exact rational test groups')
    band=[('7.3','8.3',2*Q('0.45')**2*Q(1,10**24))]
    p=air_cap(1,Q(1,8960),'0.0000000168',band)
    print('air reference W',float(p),'resource multiplier for 1 W',float(1/p))
    band=[('7.3','8.3',Q('0.9')/10**24)]
    p=calibrated_cap(70000,3160,band)
    print('ETA nominal conditional W',float(p),'multiplier for 1 W',float(1/p))


if __name__=='__main__': selftest()
