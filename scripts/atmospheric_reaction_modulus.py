"""Zero-budget root modulus for the actual affine-Hodge reaction costs.
Real arithmetic result; numerical evaluations are not outward-rounded.
"""
import math
import numpy as np
from atmospheric_plasma_core import affordable_extent

CHANNELS=((.8,1/8),(-.15,1/8),(-.8,-1/8),(-.65,-2/8))

def cost(c,s,m,d,x):
    # Stable signed difference at fixed displacement.
    return float(c*x-np.sum(d*d*s*x/(2*m*(m+s*x))))

def root_modulus(channel,mmax,cap,delta):
    """Common admitted interval cap, positive Hodge <= mmax, cost/budget defect delta.
    Attachment is always downhill and its common-cap extent error is zero.
    For other channels, derivative at a clipped root is nonnegative.
    """
    c,s=CHANNELS[channel]
    if not all(math.isfinite(v) for v in (mmax,cap,delta)) or mmax<=0 or cap<0 or delta<0:raise ValueError('invalid bound')
    if cap==0 or channel==1:return 0.
    mu=abs(s*c)/mmax
    if c>0:mu=min(mu,c/(2*cap))
    return min(cap,math.sqrt(2*delta/mu))

def compare(channel,m,d,m2,d2,H,J,cap,cap2):
    c,s=CHANNELS[channel];m,d,m2,d2=map(lambda x:np.asarray(x,float),(m,d,m2,d2));C=min(cap,cap2)
    if min(cap,cap2,H,J)<0 or np.any(m+s*cap<=0) or np.any(m2+s*cap2<=0) or np.any(m<=0) or np.any(m2<=0):raise ValueError('invalid reaction domain')
    f=lambda x:cost(c,s,m,d,x);g=lambda x:cost(c,s,m2,d2,x)
    x=affordable_extent(cap,H,f);y=affordable_extent(cap2,J,g)
    lo=min(float(m.min()),float(m2.min()),float((m+s*C).min()),float((m2+s*C).min()))
    hi=max(float(m.max()),float(m2.max()),float((m+s*C).max()),float((m2+s*C).max()))
    # Integrate the difference of gradients: |D^2-D'^2| and inverse-square Hodge difference.
    delta=C*abs(s)/2*(np.sum(abs(d*d-d2*d2))/lo**2+2*np.sum(d2*d2*abs(m-m2))/lo**3)+abs(H-J)
    bound=abs(cap-cap2)+root_modulus(channel,hi,C,float(delta))
    return x,y,bound

if __name__=='__main__':
    rng=np.random.default_rng(369);count=active=zero=0;maxratio=0.
    for k in range(4):
        for _ in range(1000):
            m=rng.uniform(1.3,2,4);d=rng.uniform(-5,5,4);m2=m+rng.normal(0,.003,4);d2=d+rng.normal(0,.003,4)
            cap=float(rng.uniform(.01,1));cap2=max(0.,cap+float(rng.normal(0,.003)));H=float(rng.choice([0.,.001,.1,1.]));J=max(0.,H+float(rng.normal(0,.0001)))
            x,y,b=compare(k,m,d,m2,d2,H,J,cap,cap2)
            assert abs(x-y)<=b+1e-12,(k,x,y,b)
            count+=1;active+=int(x<cap or y<cap2);zero+=int(H==0 or J==0)
            if b:maxratio=max(maxratio,abs(x-y)/b)
    print(count,'reaction root checks;',active,'active;',zero,'zero-budget;',maxratio,'max error/bound')
