"""Planetary distance/orientation coupling: moving linked flux and mechanical work.

Classical Faraday and coupled inductors; user hypothesis distinct from
DASHI construction. All inputs conditional until linked field measured.
No Earth's intrinsic stationary magnetic field counted as free energy.
"""
import sympy as S

def mutual_work():
    # lambda_s=Ls Is+M i; lambda_l=L i+M Is; dot M is signed.
    Is,i,Ids,idot,Ls,L,M,Mdot=S.symbols('Is i Ids idot Ls L M Mdot',real=True)
    Rs,Rl=S.symbols('Rs Rl',positive=True)
    vs=Rs*Is+Ls*Ids+M*idot+Mdot*i
    vl=Rl*i+L*idot+M*Ids+Mdot*Is
    dU=Ls*Is*Ids+L*i*idot+M*(Ids*i+Is*idot)+Mdot*Is*i
    mechanical_out=Is*i*Mdot
    assert S.expand(Is*vs+i*vl-Rs*Is**2-Rl*i**2-dU-mechanical_out)==0
    # Shorted passive secondary and fixed primary current: emf = -Is Mdot.
    assert S.expand(vl.subs(Ids,0)-Rl*i-L*idot-Mdot*Is)==0
    return dict(electrical_input=Is*vs+i*vl,storage_rate=dU,heat=Rs*Is**2+Rl*i**2,
                mechanical_output=mechanical_out)

def flux_derivative(r,theta,rdot,tdot,field,area_turn):
    flux=area_turn*field*S.cos(theta)
    return S.expand(-S.diff(flux,r)*rdot-S.diff(flux,theta)*tdot)

def linked_flux_harmonic(flux_rms,omega,series_R,series_L,load_R):
    """RMS complex flux harmonic, impressed external linked flux.
    Exact periodic RL response; external source backreaction separate.
    omega rad/s, R ohm, L H, flux Wb-turn.
    """
    F=S.sympify(flux_rms);w,R,L,Q=map(S.Rational,(omega,series_R,series_L,load_R))
    if min(w,R,Q)<=0 or L<0:raise ValueError('RL domain')
    V=-S.I*w*F;i=S.cancel(V/(R+Q+S.I*w*L))
    p=S.simplify((i*S.conjugate(i)).expand());use=S.simplify(Q*p)
    src=S.simplify(S.re(V*S.conjugate(i)))
    assert S.simplify(src-(R+Q)*p)==0
    return dict(useful=use,loss=R*p,impressed_source=src,current=i)

def reverse_flux(omega,series_R,series_L,target,cost=0):
    w,R,L,Y,C=map(S.Rational,(omega,series_R,series_L,target,cost))
    if min(w,R)<=0 or min(L,Y,C)<0:raise ValueError('inverse domain')
    # Best fixed real resistor at single harmonic, no reactive compensation.
    Q=S.sqrt(R**2+(w*L)**2)
    return dict(load_R=Q,required_flux_rms=S.sqrt(2*(R+Q)*(Y+C))/w,
                compensated_lower_flux_rms=S.sqrt(4*R*(Y+C))/w)

def multi_harmonic(fluxes,series_R,series_L,load_R):
    """One fixed load across nonzero distinct orthogonal harmonics.
    Frequencies must be positive integer multiples of a common base for
    exact period orthogonality; supplied as (harmonic, omega_base, flux)."""
    if not fluxes:raise ValueError('empty spectrum')
    base=S.Rational(fluxes[0][1]);seen=set();P=0;loss=0;outer=0
    for k,w,F in fluxes:
        if not isinstance(k,int) or k<=0 or k in seen or S.Rational(w)!=base:
            raise ValueError('incompatible harmonic carrier')
        seen.add(k);r=linked_flux_harmonic(F,k*base,series_R,series_L,load_R)
        P+=r['useful'];loss+=r['loss']
        outer+=(k*base)**2*F*S.conjugate(F)/(4*S.Rational(series_R))
    assert S.simplify(outer-P).is_nonnegative is True
    return dict(useful=S.simplify(P),loss=S.simplify(loss),independent_match_outer=S.simplify(outer))

def fixture():
    mutual_work()
    r,t,rd,td=S.symbols('r theta rd td',real=True)
    b=S.symbols('b',real=True)
    assert flux_derivative(r,t,rd,td,b/r**2,1).subs({rd:0,td:0})==0
    assert linked_flux_harmonic(1,1,1,0,1)['useful']==S.Rational(1,4)
    assert linked_flux_harmonic(0,1,1,0,1)['useful']==0
    assert reverse_flux(1,1,0,1)['required_flux_rms']==2
    assert multi_harmonic([(1,1,S.Integer(1)),(2,1,S.Integer(1))],1,0,1)['useful']==S.Rational(5,4)
    print('PASS reciprocal motional energy ledger and periodic flux inverse controls',flush=True)
if __name__=='__main__':fixture()
