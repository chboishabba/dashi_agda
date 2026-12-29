#!/usr/bin/env python3
"""W41/W46 leading weak-field static KK charge/current reverse bounds.
Not an admitted source or a nonlinear Einstein-Vlasov theorem.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
import json
import sympy as s


def main():
    f,w,v2,E,T,B,D,S,eps=s.symbols('f w v2 E T B D S eps',positive=True)
    q=s.symbols('q',real=True); gamma=1/s.sqrt(6); alpha=2*gamma
    b=1+(s.exp(alpha*q)-1)/f; Z=b**3
    m=s.exp(-gamma*q)*s.sqrt(1-w+w/b**2)
    assert s.simplify(s.diff(m,q).subs(q,0)+gamma+alpha*w/f)==0
    assert s.simplify(s.diff(Z,q).subs(q,0)-s.sqrt(6)/f)==0
    assert s.simplify(s.diff(B*Z+D/Z,q).subs(q,0)-s.sqrt(6)*(B-D)/f)==0
    # Static Laue: integrated ordinary support trace plus carrier trace equals total energy.
    # Geometric Maxwell stress trace=B+D. Additional KK scalar charge=-alpha*T/f.
    scalar=-gamma*E-alpha*T/f+s.sqrt(6)*(B-D)/f
    active=s.simplify(E-2*gamma*scalar)
    assert s.simplify(active-(4*E/3+2*T/(3*f)-2*(B-D)/f))==0
    lower=4*E/3+2*T/(3*f)-4*v2*eps*T/f**2
    assert s.simplify(active.subs({B:2*v2*eps*T/f,D:0})-lower)==0
    assert s.simplify(lower.subs(eps,f/(6*v2))-4*E/3)==0
    assert s.simplify(lower.subs(eps,f/(6*v2)+f*f*E/(3*v2*T)))==0
    # Integrated oriented Maxwell stress: eigenvalues U(1-2*c_i), sum=U.
    # Discrete positive kernel control of |Jx.Jy| <= v2*(rho_x T_y+T_x rho_y)/2
    # after removing the common charge-to-mass prefactor squared.
    rng=Random(369);checks=0
    for _ in range(1000):
        rho=[Q(rng.randint(1,100),17) for i in range(5)]
        trace=[r*Q(rng.randint(0,100),100) for r in rho]
        v=Q(rng.randint(1,100),100)
        # Rational current proposal inside local Cauchy bound, including signed directions.
        j=[]
        for r,t in zip(rho,trace):
            z=tuple(Q(rng.randint(-10,10),10) for k in range(3))
            j.append(tuple(v*t*x/3 for x in z))
            assert sum(x*x for x in j[-1])<=v*v*r*t
        k=[[Q(0) for i in range(5)] for j0 in range(5)]
        for i in range(5):
            for l in range(i,5):k[i][l]=k[l][i]=Q(rng.randint(1,50),19)
        lhs=sum(k[i][l]*sum(x*y for x,y in zip(j[i],j[l])) for i,l in product(range(5),repeat=2))
        rhs=v*v*sum(k[i][l]*trace[i]*rho[l] for i,l in product(range(5),repeat=2))
        assert lhs<=rhs;checks+=1
    # Both signs possible in the scalar-charge-only comparator; support alone is not a realization.
    # chi=1/3 isotropic Maxwell orientation; chi=1 aligned magnetic field.
    for i in range(21):
        for j0 in range(21-i):
            c=[Q(i,20),Q(j0,20),Q(20-i-j0,20)]
            chi=max(1-2*x for x in c)
            assert Q(1,3)<=chi<=1;checks+=1
    # Optional DEC support bound: E >= T+(1+chi)*B (electric energy only adds cost).
    chi=s.symbols('chi',positive=True)
    coeff=2/f-4*(1+chi)/3
    support_lower=s.simplify(active.subs({E:T+(1+chi)*B,D:0}))
    assert s.simplify(support_lower-(4*T/3+2*T/(3*f)-coeff*B))==0
    necessary=f*(1+2*f)/(2*v2*(3-2*f*(1+chi)))
    assert s.simplify(support_lower.subs(B,2*v2*necessary*T/f))==0
    # W66/W69 normalized density and speed in a FLAT reference comparator only.
    flat_eps=Q('.012508')/4
    assert flat_eps==Q('.003127')
    assert 2*Q('.05')*flat_eps/Q('.1')==flat_eps
    assert flat_eps<Q('.1')/(6*Q('.05'))
    assert necessary.subs({f:Q('.1'),v2:Q('.05'),chi:Q(1,3)})==Q(18,41)
    assert necessary.subs({f:Q('.1'),v2:Q('.05'),chi:1})==Q(6,13)
    # Necessary epsilon for outward massless monopole, even optimistically T<=E.
    rows=[]
    for ff,ss in product(map(Q,['1','.1','.01','.001']),map(Q,['.05','.25','1'])):
        # ss bounds v^2, not v; v is dimensionless speed / c.
        threshold=ff*(1+2*ff)/(6*ss)
        rows.append(dict(f=str(ff),v2=str(ss),epsilon_no_extra_gain=str(ff/(6*ss)),epsilon_necessary_repulsion=str(threshold)))
    assert Q('.1')*(1+2*Q('.1'))/(6*Q('.05'))==Q('.4')
    c=299792458;G=Q('6.67430e-11');g=Q('9.80665')
    scale=g*c*c/G # energy for dimensionless source coefficient 1 and receiver r=1m
    assert scale>Q('1.32e28') and scale<Q('1.33e28')
    out=dict(symbolic='PASS',kernel_and_orientation_controls=checks,thresholds=rows,unit_coefficient_1g_1m_energy_J=str(scale),physical_admission=False)
    print(json.dumps(out,indent=2))


if __name__=='__main__':main()
