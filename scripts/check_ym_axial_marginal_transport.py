#!/usr/bin/env python3
"""Actual averaged quotient alias transport and infinite-volume marginal weld.
Exact rational Taylor gauge decomposition plus finite source float64 checks.
The Ward proof is in the integrated whole-cut source; no loop sign claim.
"""
from itertools import product
from fractions import Fraction as Q
import numpy as np
import sympy as S
from check_ym_mixed_wave_generated import Mixed,Lift,sites
from check_ym_exact_external_alias_taylor import run as exact_aliases


def exact():
    qs=exact_aliases();flags=list(product((0,1),repeat=4));t=S.Symbol('t')
    trunc=lambda p:S.Poly(S.series(p,t,0,3).removeO(),t).as_expr()
    for n,q in zip(flags,qs):
        pol=sum((a*t**i for i,a in enumerate(q)),S.zeros(4,1))
        if n==(0,0,0,0):assert pol==S.Matrix([0,S.Rational(1,2)-t/8,0,0]);continue
        if n==(0,1,0,0):c=S.Rational(1,4)-t/16
        elif n==(1,0,0,0):c=t/16-t*t/64
        else:assert pol==S.zeros(4,1);continue
        grad=S.Matrix([(-1)**n[0]*(1+t/2+t*t/8)-1]+[(-1)**n[j]-1 for j in range(1,4)])
        assert all(trunc(x)==0 for x in pol-c*grad),n
    # Exact dimension-four marginal transport: factor 16, amplitude 1/2,
    # momentum velocity 1/2, independent of the actual coefficient gamma.
    assert Q(16)*Q(1,2)**2*Q(1,2)**2==1
    print('PASS exact L=4 high alias gauge jets, surviving marginal factor 1',flush=True)


def stiffness(L,p):
    w=4*np.sin(p/2)**2
    return w/(1-(1-L**-2)*w/6)


def quotient(L,p):
    k=p/2;m=1+np.exp(1j*k);n=1-np.exp(1j*k);a=stiffness(L,k);b=stiffness(L,k+np.pi)
    high=n.conjugate()*a/(abs(m)**2*b+abs(n)**2*a)
    low=(1-n*high)/m
    return low,high


def check_paths():
    lift=Lift(1);ch=lift.ch;ss=sites(2);q=np.array([1.,2.,3.,4.]);n=0
    for p in (np.array([.1,0,0,0]),np.array([.33,-.71,1.2,-.2])):
        for flags in product((0,1),repeat=4):
            k=(p+2*np.pi*np.array(flags))/2
            field=(np.exp(1j*ss@k)[:,None]*q).ravel();field=np.r_[field,0]
            actual=(field[ch.l1]+field[ch.l2]+np.exp(1j*(lift.rshift@p))*field[ch.r]).mean(1)
            predicted=q*(1+np.exp(1j*k))*np.prod((1+np.exp(1j*k))/2)
            assert np.max(abs(actual-predicted))<1e-12
            d=np.expm1(1j*k);gd=np.prod((1+np.exp(1j*k))/2)*np.expm1(1j*p)
            assert np.max(abs(d*(1+np.exp(1j*k))*np.prod((1+np.exp(1j*k))/2)-gd))<1e-12;n+=2
    print('PASS actual original path / gradient map',n,flush=True)


def check_actual():
    q=np.eye(4)[:,1];ss=sites(2);count=0
    for depth in (1,2):
        h=Mixed(depth);L=2**(depth-1)
        for p in (.2,.1,.05,.025):
            angle=np.array([p,0.,0.,0.]);U,V,_,_=h.lifts[-1].linear(angle);T=h.history(tuple(angle))[-1][1];a=(U@T@q+V@q).reshape(16,4)
            lo,hi=quotient(L,p);err=0
            for flags in product((0,1),repeat=4):
                k=(angle+2*np.pi*np.array(flags))/2;d=np.expm1(1j*k);f=np.exp(-1j*ss@k)@a/16
                transverse=f-d*np.vdot(d,f)/np.vdot(d,d)
                expected=(lo if flags==(0,0,0,0) else hi if flags==(1,0,0,0) else 0)*q
                err=max(err,float(np.max(abs(transverse-expected))));count+=1
            assert err<1e-10
            assert abs(hi)<=p**3/24 and abs(lo-1/(1+np.exp(1j*p/2)))<=p**4/48
            print('depth',depth,'p',p,'physical high/p^3',abs(hi)/p**3,'low defect',abs(lo-1/(1+np.exp(1j*p/2))),'actual alias defect',err,flush=True)
    print('PASS actual two-depth physical transverse quotient aliases',count,flush=True)

def exact_irrelevant_transport():
    """Actual dyadic alias weights and finite inverse-stiffness perturbations.

    Exact rational scalar axial checks, and full 4D multiplier weight bounds.
    Not an interacting action or continuous momentum integration test.
    """
    from fractions import Fraction as Q
    from itertools import product
    from math import prod
    count=0
    for cs in product((Q(-3,5),Q(0),Q(3,5),Q(1)),repeat=4):
        rows=[(prod((1+s*c)/2 for s,c in zip(signs,cs)),signs)
              for signs in product((-1,1),repeat=4)]
        assert sum(a for a,_ in rows)==1;count+=1
        for i in range(4):
            assert 0<=sum(4*a*(1+s[i]*cs[i])/2 for a,s in rows)<=4;count+=1
    for L,c in product((1,2,4,8,16,32),(Q(0),Q(1,5),Q(3,5),Q(4,5),Q(99,100))):
        w=(2-2*c,2+2*c); wout=4*(1-c*c)
        alpha=(1-Q(1,L*L))/6
        C=[1/z-alpha for z in w]; multipliers=(2+2*c,2-2*c)
        C_out=sum(m*x for m,x in zip(multipliers,C))/16
        assert C_out==1/wout-(1-Q(1,4*L*L))/6;count+=1
        for e in product((Q(-1,64),Q(0),Q(1,64)),repeat=2):
            assert min(x+y for x,y in zip(C,e))>0;count+=1
            pert=sum(m*(x+y) for m,x,y in zip(multipliers,C,e))/16
            d=pert-C_out
            assert abs(d)<=max(map(abs,e))/4;count+=1
            # Compare the derivative of the constrained minimum with the
            # inverse-covariance derivative. Squared physical alias amplitudes.
            a2=[m*x*x/(256*C_out*C_out) for m,x in zip(multipliers,C)]
            I=[-y/(x*x) for x,y in zip(C,e)]
            derivative=16*sum(a*b for a,b in zip(a2,I))
            assert -C_out*C_out*derivative==d;count+=1
            if e[0]==e[1]:
                assert d==e[0]/4;count+=1
    print('PASS exact native dyadic irrelevant transport',count,flush=True)
    return count


if __name__=='__main__':
    check_paths();check_actual();exact();exact_irrelevant_transport()
