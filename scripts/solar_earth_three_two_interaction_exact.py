"""Exact abstract 3:2 interaction and Floquet selection controls.

Reuse the signed Fourier carrier and classical Hamiltonian action
accounting. No terrestrial constitutive coefficient, hardware,
operating frequency, nonlinear material reachability or measured gain.
"""
import sympy as S
from math import gcd
from functools import reduce
from solar_earth_three_two_phase_geometry import mean_product

def lattice(shifts):
    shifts=list(shifts)
    if any(type(k)!=int for k in shifts):raise ValueError('integer harmonic indices')
    return reduce(gcd,map(abs,shifts),0)

def allowed(source,target,shifts):
    """Necessary harmonic support in a linear periodic operator.
    Infinite integer lattice; not sufficient for nonzero matrix element."""
    if type(source)!=int or type(target)!=int:raise ValueError('harmonic index')
    g=lattice(shifts)
    return (target-source)%g==0 if g else target==source

def support_components(indices,shifts):
    """Exact finite graph of the signed retained Fourier indices.
    Missing endpoints are not wrapped into the chart."""
    ids=set(indices);steps=set(shifts)|{-k for k in shifts}
    if any(type(k)!=int for k in ids|steps):raise ValueError('integer chart')
    components=[]
    while ids:
        pending=[min(ids)];ids.remove(pending[0]);part=set(pending)
        while pending:
            j=pending.pop()
            for k in steps:
                v=j+k
                if v in ids:ids.remove(v);part.add(v);pending.append(v)
        components.append(tuple(sorted(part)))
    return components

def finite_block_control(indices,shift):
    """Representative scalar invertible block. A particular finite
    example, not a Maxwell truncation/tail or physical constitutive fit."""
    n=len(indices)
    A=S.Matrix(n,n,lambda i,j: 4+S.I*indices[i] if i==j else
                 S.Rational(1,2) if abs(indices[i]-indices[j])==shift else 0)
    parts=support_components(indices,[shift])
    for part in parts:
        for other in parts:
            if part!=other:
                assert all(A[indices.index(i),indices.index(j)]==0 for i in part for j in other)
    # Strict row diagonal dominance gives invertibility in this fixture.
    assert all(abs(A[i,i])>sum(abs(A[i,j]) for j in range(n) if j!=i) for i in range(n))
    return parts

def hamiltonian():
    """One low-frequency envelope and two labelled high-frequency
    modes. Labels +,- denote candidate directional channels, not
    spatially realized waves. Same mirror-symmetric interaction.
    Formal conjugates independent for differentiation, then paired.
    """
    a,b,c,A,B,C=S.symbols('a b c A B C')
    g=S.symbols('g',real=True)
    z=(a,b,c);bar=(A,B,C)
    H=g*(a**3*(B**2+C**2)+A**3*(b**2+c**2))
    f=S.Matrix([-S.I*S.diff(H,v) for v in bar])
    fc=S.Matrix([S.I*S.diff(H,v) for v in z])
    rates=S.Matrix([S.expand(v*F+u*G) for u,v,F,G in zip(z,bar,f,fc)])
    energy=2*a*A+3*b*B+3*c*C
    assert S.expand(2*rates[0]+3*rates[1]+3*rates[2])==0
    assert S.expand(sum(S.diff(H,u)*F+S.diff(H,v)*G for u,v,F,G in zip(z,bar,f,fc)))==0
    swap={b:c,c:b,B:C,C:B};conj=dict(zip(z+bar,bar+z))
    axial=S.expand(3*(rates[1]-rates[2]))
    assert S.expand(axial.xreplace(swap)+axial)==0
    assert S.expand(axial.xreplace(conj)+axial)==0
    assert S.expand(axial.subs({c:b,C:B}))==0
    return dict(z=z,bar=bar,g=g,H=H,f=f,fc=fc,rates=rates,
                energy=energy,axial_exchange=axial)

def forced_ledger():
    """Generic envelope source and damping accounting. Drives are
    independent supplied complex efforts, NOT a calibrated source port.
    Directional damping labels may be interpreted as outputs only
    under a separate physical load realization."""
    r=hamiltonian();z,bar=r['z'],r['bar'];w=(2,3,3)
    d=S.symbols('d:3',nonnegative=True)
    s=S.symbols('s:3');sc=S.symbols('sc:3')
    f=[F-k*u+v for F,k,u,v in zip(r['f'],d,z,s)]
    fc=[F-k*u+v for F,k,u,v in zip(r['fc'],d,bar,sc)]
    derivative=sum(k*(v*F+u*G) for k,u,v,F,G in zip(w,z,bar,f,fc))
    supplied=sum(k*(v*e+u*ec) for k,u,v,e,ec in zip(w,z,bar,s,sc))
    losses=[2*k*gamma*u*v for k,gamma,u,v in zip(w,d,z,bar)]
    assert S.expand(derivative-supplied+sum(losses))==0
    return dict(energy_derivative=S.expand(derivative),supplied=supplied,
                damping=losses,physical_admission=False)

def restored_comparison(incident,passive_lower,active_useful,controller_input,other_loss,reflected):
    """Exact scalar necessary ledger for one restored active cycle.
    Controller input includes gross paid work, no hidden storage release.
    A feasible passive lower witness suffices to exclude an active
    candidate; positive margin versus a lower witness is NOT certification."""
    raw=list(map(S.sympify,(incident,passive_lower,active_useful,controller_input,other_loss,reflected)))
    if any(v.is_Rational is not True or v<0 for v in raw):raise ValueError('exact nonnegative work')
    I,P,A,C,L,R=raw
    if P>I or I+C!=A+L+R:raise ValueError('restored work ledger')
    return dict(net=A-C,advantage_upper_vs_best=A-C-P,
                status='EXCLUDED_BY_PASSIVE_WITNESS' if A-C<=P else 'UNRESOLVED_VS_BEST_PASSIVE',
                physical_admission=False)

def fixture():
    # Single-harmonic modulation at either carrier cannot connect the
    # two carrier classes, including both real-field conjugate branches.
    for source in (-2,2):
        for target in (-3,3):assert not allowed(source,target,[3])
    for source in (-3,3):
        for target in (-2,2):assert not allowed(source,target,[2])
    for shift in (2,3):
        parts=finite_block_control(list(range(-6,7)),shift)
        assert all(not ({2,-2}&set(p) and {3,-3}&set(p)) for p in parts)
    assert allowed(2,3,[1]) # arithmetic possibility only
    assert allowed(2,3,[2,3])
    assert mean_product(1,1)==0
    r=hamiltonian()
    sub=dict(zip(r['z']+r['bar'],[1,1+S.I,1-S.I,1,1-S.I,1+S.I]))
    sub[r['g']]=1
    rates=r['rates'].subs(sub).applyfunc(S.simplify)
    assert rates==S.Matrix([0,-8,8])
    assert S.simplify(r['axial_exchange'].subs(sub))==-48
    # Equal initial action, unequal phase, opposite instantaneous exchange.
    # Not a sustained flux or output witness.
    forced_ledger()
    q=restored_comparison(1,1,S.Rational(5,4),S.Rational(1,2),S.Rational(1,4),0)
    assert q['status']=='EXCLUDED_BY_PASSIVE_WITNESS' and q['net']==S.Rational(3,4)
    assert restored_comparison(1,0,1,0,0,0)['status']=='UNRESOLVED_VS_BEST_PASSIVE'
    print('PASS exact 3:2 Floquet class exclusion, Hamiltonian signed exchange and restored-work comparator',flush=True)
if __name__=='__main__':fixture()
