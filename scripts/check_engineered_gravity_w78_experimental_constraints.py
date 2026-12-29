from fractions import Fraction as Q
from math import log, pi, sqrt
import json

def fit(x,y):
    n=len(x); a=sum(x)/n;b=sum(y)/n
    slope=sum((u-a)*(v-b) for u,v in zip(x,y))/sum((u-a)**2 for u in x)
    offset=b-slope*a
    r2=1-sum((v-offset-slope*u)**2 for u,v in zip(x,y))/sum((v-b)**2 for v in y)
    return slope,offset,r2

def main():
    rpm=list(map(Q,[4000,4200,4400,4600,4800,5000])); y=[Q(v,100) for v in [17,19,20,21,22,23]]
    freq=[Q(v,10) for v in [31,32,33,34,35,36]]; z=[Q(v,100) for v in [22,23,24,26,29,32]]
    a=fit(rpm,y);b=fit(freq,z);assert a==(Q(1,17500),Q(-113,2100),Q(48,49))
    # Same-regime monomial cannot account for low-speed null and reported endpoint ratio.
    # Conditional assumption of common apparatus/drive, NOT actual replication match.
    null=Q(1,1000); assert y[-1]/y[0]<(rpm[-1]/rpm[0])**2
    assert y[0]*(Q(550)/rpm[0])**2>null
    n_steady=log(float(y[-1]/y[0]))/log(float(rpm[-1]/rpm[0]));n_null=log(float(y[0]/null))/log(float(rpm[0]/550))
    assert n_steady<n_null
    # A bilinear interaction between normalized frequency and speed is invisible
    # on the union of both slices (plus arbitrary braking-only coupling).
    import sympy as s
    r,f,alpha,c,d=s.symbols('r f alpha c d');h=c*(r-4300)*(f-2)+d*alpha
    assert h.subs({f:2,alpha:0})==0 and h.subs({r:4300,alpha:0})==0
    assert h.subs({r:5000,f:s.Rational(36,10),alpha:-5})!=0
    # Pressure-scale comparator, not inference of local differential pressure on sample.
    g=9.80665; rho=1.2; H=3.; p5=5*133.322387415;p8=8*133.322387415
    hydro=rho*g*H; loss=.005*hydro; assert p5/loss>3000
    # 2% held-force fractional difference on 10g test mass.
    mass=.01; frac=.02; force=mass*g*frac; area=force/p8
    # If fixed angular source at R=.1375 is far field, no 3m column of constant acceleration from isolated monopole.
    # local field ratio for point comparator (not apparatus fit).
    rr=(.1/3)**2
    # static-null vs claimed 1992 minimum, converted from percent.
    assert Q(5,10000)/Q(2,10**8)==25000
    out={'rpm_fit':[str(v) for v in a],'rf_fit':[str(v) for v in b],'endpoint_power':n_steady,'conditional_null_min_power':n_null,'quadratic_550_from_4000_percent':float(y[0]*(Q(550)/rpm[0])**2),'rf_endpoint_power':log(float(z[-1]/z[0]))/log(float(freq[-1]/freq[0])),'pressure_Pa':[p5,p8],'hydrostatic_3m_Pa':hydro,'hypothetical_0p5pct_hydrostatic_change_Pa':loss,'pressure_ratio':p5/loss,'illustrative_force_N':force,'illustrative_effective_area_m2':area,'point_field_ratio_3m_0p1m':rr,'static_null_ratio':25000,'raw_experimental_replay':False}
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
