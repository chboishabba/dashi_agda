#!/usr/bin/env python3
"""Exact active exterior receiver energy and original W37 brane discriminator."""
from fractions import Fraction as Q
import argparse, json, math
from pathlib import Path
import sympy as s
G=Q('6.67430e-11'); c=299792458; g=Q('9.80665')

def gram(b, points, first=0):
    # 4 pi times Riesz Gram for radial gradient, in the exterior Dirichlet norm.
    def entry(p,q):
        r,t=abs(p),abs(q); x=b*b/(p*q)
        f=(1+3*x)/(1-x)**3-sum((l+1)*(2*l+1)*x**l for l in range(first))
        return b*f/(r*r*t*t)
    return s.Matrix([[entry(p,q) for q in points] for p in points])

def exact_energy(b,points,y,first):
    K=gram(b,points,first); v=s.Matrix(y)
    assert all(K[:i,:i].det()>0 for i in range(1,len(points)+1))
    coeff=K.inv()*v; assert K*coeff==v
    # gamma^2=1/6. Targets are radial acceleration, not scalar gradient.
    E=s.factor((v.T*coeff)[0]*s.Rational(3,2)/G)
    return dict(radius_m=str(b),points_m=list(map(str,points)),target_m_s2=list(map(str,y)),first_l=first,energy_J=str(E),energy_float_J=float(E),coefficients=list(map(str,coeff)))

def main():
    x=s.symbols('x'); F=1/(1-x)
    assert s.simplify(2*x*s.diff(x*s.diff(F,x),x)+3*x*s.diff(F,x)+F-(1+3*x)/(1-x)**3)==0
    # Actual W37 tuned AdS Friedmann, dimensionless rho/sigma = u.
    u,p=s.symbols('u p',real=True)
    H2=u*(2+u); Hd=-3*(1+u)*(u+p)
    assert s.expand(H2+Hd+(u+3*p+2*u*u+3*u*p))==0
    t=s.symbols('t',positive=True); ur=s.sqrt(1+t**-2)-1; pr=-ur-t*s.diff(ur,t)/3
    assert s.simplify(H2.subs(u,ur)-1/t**2)==0
    assert s.simplify((H2+Hd).subs({u:ur,p:pr}))==0
    a=g/200
    rows=[]
    for b in map(Q,['.138','.5','.9']):
        for first in (0,1,2):
            for pts,yy in [([Q(3)],[a]),([Q(1),Q(3)],[a,a]),([Q(1),Q(3),Q(-3)],[a,a,Q(0)])]:
                rows.append(exact_energy(b,pts,yy,first))
    # Gram constraints must increase cost; removing harmonics cannot improve it.
    for i in range(0,len(rows),3):
        es=[s.Rational(z['energy_J']) for z in rows[i:i+3]];assert es[0]<=es[1]<=es[2]
    for i in range(0,len(rows),9):
        for j in range(3): assert s.Rational(rows[i+j]['energy_J'])<=s.Rational(rows[i+3+j]['energy_J'])<=s.Rational(rows[i+6+j]['energy_J'])
    # W37 exact source a=t: horizon gain positive yet comoving tide zero.
    # For eta=asinh(1/t), conformal weight dt/t on [1,2].
    from scipy.integrate import quad
    J=math.log(2); A=quad(lambda t:math.exp(math.asinh(1/t))/t,1,2)[0]; B=quad(lambda t:math.exp(-math.asinh(1/t))/t,1,2)[0]
    gain=math.sqrt(A*B)/J-1; assert gain>0
    out=dict(rows=rows,brane=dict(horizon_gain=gain,comoving_relative_tide_s_2=0,physical_admission=False),physical_calibration=False,raw_experiment_replay=False)
    p=argparse.ArgumentParser();p.add_argument('--receipt',required=True);args=p.parse_args();Path(args.receipt).write_text(json.dumps(out,indent=2)+'\n')
    for z in rows: print(z['radius_m'],z['first_l'],z['points_m'],z['energy_float_J'])
    print('W37 horizon gain',gain,'comoving tide zero; 27 exact exterior energy optima PASS')
if __name__=='__main__':main()
