"""Actual frozen collar clock-glancing scalar limit; not full normal convergence."""
import argparse,json
from pathlib import Path
import sympy as S


def exact():
    t,n=S.symbols('t n',positive=True);B=S.sqrt(1+t*t)
    a=t*S.cosh(n)-B*S.sinh(n);c=B*S.cosh(n)-t*S.sinh(n);N=c/B
    assert S.simplify(S.diff(N/a,n)-1/(B*a*a))==0
    b=1/(a*a)-1/(t*t*N*N)
    assert S.simplify(b.subs(n,0))==0
    slope=S.simplify(S.diff(b,n).subs(n,0));assert S.simplify(slope-2/(B*t**3))==0
    # k=epsilon^-3, n=epsilon^2 x, z=i k/t+epsilon^-1 sigma.
    e,x,s,K,mu=S.symbols('e x sigma K mu',nonzero=True);z=S.I/(t*e**3)+s/e;q=1/(t*e**3)
    # Principal normal coefficient, rescale by epsilon^4; geometry Taylor remainder O(e^2).
    v=S.expand(e**4*(z*z+q*q));assert v==2*S.I*s/t+e**2*s*s
    # General scalar normal admittance mu/e²: no use of flat lambda²=z²+q².
    row=S.expand(e**4*(z*z+q*q+(8*K*z*z+6*K*q*q)/(mu/e**2)))
    assert S.simplify(row.subs(e,0)-(2*S.I*s/t-2*K/(t*t*mu)))==0
    # Harmonic residual clock row C0=-6K (z²+q²)u/(mu/e²).
    gauge=S.expand(-6*K*e**2*(z*z+q*q)/(mu/e**2));assert S.simplify(gauge.subs(e,0)+12*K*S.I*s/(t*mu))==0
    # Weyl identity Im mu = Im zeta * integral/trace^2 >0 for Re sigma>0;
    # clock root requires mu=(2K/t²)/zeta with strictly negative Im.
    p,r,C=S.symbols('p r C',real=True,positive=True);assert S.simplify(S.im(C/(p+S.I*r))+C*r/(p*p+r*r))==0
    return dict(exact_checks=6,normal_scale='k^(-2/3)',frequency_detuning='k^(1/3)',turning_slope='2/(sqrt(1+t^2)*t^3)',leading_clock_growing_root_excluded=True,actual_curved_normal_convergence=False,uniform_coupled_admission=False,physical_admission=False)


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args();out=exact();a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
