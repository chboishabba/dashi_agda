"""Actual occupied-leaf scalar Hessian bounds and periodic envelope lift.
All bounds are rational and uniform; no sampled derivative maximum.
Conditional on the original exact orbit, phase coefficients and fixed leaf.
No measured physical admission, checkpoint execution or kernel claim.
"""
import sympy as S
from bisect import bisect_left,bisect_right
from solar_steelman_history_exact_bounds import abs_upper,outward
from solar_steelman_history_multiperiod_tube import gains,budget,choose_radius
from solar_steelman_nonlinear_history_quotient import branch_budget

def q(x):
    x=S.sympify(x)
    if x.is_Rational is not True:raise TypeError('rational bound required')
    return x

def mag(x):return outward(abs_upper(x),'upper')

def ratio_jet(floor,s1,s2,R):
    """Norms on ambient infinity ball: ratio, D ratio, D² ratio.
    e=e0+e1 and phase=h1-h0 both have norm 2. Global store floor
    applies to the perturbed phase too. Nominal e=S(t).
    """
    s,s1,s2,R=map(q,(floor,s1,s2,R))
    if s<=0 or min(s1,s2,R)<0:raise ValueError('invalid store bound')
    value=1+2*(1+s1)*R/s
    first=2/s+2*value*s1/s
    second=8*s1/s**2+value*(8*s1**2/s**2+4*s2/s)
    return value,first,second

def force_jet(f0,f1,f2,ratio):
    v,d,h=ratio
    # Beat derivative <=2; force phasor derivatives are in beat phase.
    return f0*v,f0*d+2*f1*v,f0*h+4*f1*d+4*f2*v

def wave_bound(pair,k,order=0):
    # Both |1+i| and sqrt(2) are <2, with exact rational outward magnitudes.
    return 2*sum(w**order*sum(mag(v[k]) for v in pair[w]) for w in (1,2))

def model_bounds(m,a,R,gain=100,Wstar=100,r0=0):
    """Hessian restricted to the original equal-half affine leaf.
    Half store RHS is exactly half total store RHS on this leaf, so no
    artificial split denominator Hessian is introduced. Present RHS inputs
    are ambient state and two independent past-ratio samples (max norm).
    Branch preservation for the entire mixed tube is checked separately.
    """
    from solar_steelman_boundary_weld import branch
    R,g,W,r0=map(q,(R,gain,Wstar,r0))
    if R<=0 or g<0 or r0<0 or W<=0 or R>=W/2:
        raise ValueError('positive interior reservoir tube required')
    from solar_steelman_history_matrix_enclosure import metric_inverse
    H=m['H'];Hi=metric_inverse(H)/2; n=len(a['models'])
    i=m['d']['M'].rows+m['d']['N'].rows+H.rows
    nc=i+32;d=nc+5*n+4
    e0,e1,h0,h1,p=[nc+k*n for k in range(5)]
    phi,mom,Wi,heat=range(d-4,d)
    Ls,_=branch(S.Integer(2),S.Integer(1),-a['rows'][0]['X'][:1,:1])
    material={w:a['data'][w][0] for w in (1,2)}
    jets=[];floors=[]
    for _,_,c in a['models']:
        s=outward(c[0],'lower')-2*sum(mag(c[k]) for k in range(1,5))
        s1=2*sum(k*mag(c[k]) for k in range(1,5))
        s2=2*sum(k*k*mag(c[k]) for k in range(1,5))
        floors.append(s);jets.append(ratio_jet(s,s1,s2,R))
    if R>=min(floors)/2:raise ValueError('individual store halves may leave interior')
    r=max([r0]+[v[1] for v in jets]);hr=max(v[2] for v in jets)
    delta=max(1,r)*R;Y=1+delta
    branches=branch_budget([a['flows'][l] for l in a['order'][1:]],g,delta)
    rows=[S.S.Zero]*d;store=[S.S.Zero]*n
    for k,(ids,force,_) in enumerate(a['models']):
        for l,idx in enumerate(ids):
            f0,f1,f2=(wave_bound(force,l,j) for j in range(3))
            _,df,hf=force_jet(f0,f1,f2,jets[k])
            for u in range(H.rows):
                if Hi[u,idx]!=0:rows[i-H.rows+u]+=mag(Hi[u,idx])*hf
            # D²(-z f) has two cross terms; nominal z from same phasors.
            store[k]+=(wave_bound(material,idx)+R)*hf+2*df
    for l in a['order'][1:]:
        k=a['parent'][l];f=a['flows'][l]
        if f==0:raise ValueError('zero branch')
        src,dst,F=(k,l,f) if f>0 else (l,k,-f)
        F=mag(F)
        _,dr,hrk=jets[src]
        # Active L=F*x*y+g*(x-y); x is current ratio, y past ratio.
        store[src]+=(F*Y+g)*hrk+2*F*dr
        # Arrival depends only on two independent past ratio coordinates.
        store[dst]+=2*F
        # sin((h1_l-h0_l)-(h1_k-h0_k)); four unit coefficients.
        rows[p+k]+=16;rows[p+l]+=16
    for k,v in enumerate(store):rows[e0+k]=rows[e1+k]=v/2
    # Anchor sin(2*(h1_0-h0_0)-phi), norm of argument derivative 5.
    rows[p]+=50;rows[mom]+=25
    # sqrt(W/Wstar) <=2, its first/second derivative <=1/W,2/W²
    # since W-Wtube>W/2. Drive cos phase amplitude and derivatives <=2.
    ds=4+2/W;hs=4+4/W+4/W**2
    rows[i]+=2*mag(Ls.inv()[0,0])*hs
    # Reservoir feed is prescribed; RHS feed -2*i*s + i².
    rows[Wi]+=2+2*((2+R)*hs+2*ds)
    assert rows[heat]==0
    return dict(r=r,Hratio=hr,Hrhs=max(rows),row_hessian=rows,
                branch=branches,ratio_radius=delta,store_floor=min(floors),
                ambient_cap=R,admitted_branches=branches['admitted'])

def periodic_slabs(slabs,delay,period_lo,period_hi,periods):
    """Lift certified one-period phase slabs to a rational upper horizon.
    True period P is in [period_lo,period_hi]. A source phase slab [a,b]
    in cycle j lies within [j*period_lo+a,j*period_hi+b].
    Take maxima over EVERY overlapping slab, including uncertain seams.
    No substitution of a rational clock for the true period.
    """
    delay,L,U=map(q,(delay,period_lo,period_hi))
    if delay<=0 or not 0<L<=U or not isinstance(periods,int) or periods<1:
        raise ValueError('invalid periodic coverage')
    rows=[tuple(map(q,row)) for row in slabs]
    t=S.S.Zero
    for lo,hi,mu,a,b,c in rows:
        if lo!=t or hi<=lo or min(a,b,c)<0:raise ValueError('phase partition gap')
        t=hi
    if t<U:raise ValueError('incomplete phase coverage')
    starts=[v[0] for v in rows];ends=[v[1] for v in rows]
    T=periods*U;out=[];t=S.S.Zero
    while t<T:
        hi=min(t+delay,T);candidates=[]
        # Include all cycles that can intersect [t,hi].
        jlo=max(0,int(S.floor((t-ends[-1])/U)))
        jhi=int(S.floor(hi/L))
        for j in range(jlo,jhi+1):
            left=bisect_left(ends,t-j*U)
            right=bisect_right(starts,hi-j*L)
            candidates.extend(rows[left:right])
        if not candidates:raise ValueError('periodic coverage gap')
        out.append((t,hi,*(max(v[k] for v in candidates) for k in range(2,6))))
        t=hi
    return out,T

def branch_safe_cap(a,r0,gain=100,Wstar=100):
    """Explicit cap from the global positive store floor and occupied faces."""
    r0,g,W=map(q,(r0,gain,Wstar))
    rows=[]
    for _,_,c in a['models']:
        floor=outward(c[0],'lower')-2*sum(mag(c[k]) for k in range(1,5))
        if floor<=0:raise ValueError('no positive store floor')
        s1=2*sum(k*mag(c[k]) for k in range(1,5))
        s2=2*sum(k*k*mag(c[k]) for k in range(1,5))
        rows.append((floor,s1,s2))
    base=min(W/4,min(v[0] for v in rows)/4,S.S.One)
    r=max([S.S.One,r0]+[ratio_jet(*v,base)[1] for v in rows])
    flows=[abs(q(a['flows'][j])) for j in a['order'][1:]]
    if not flows or min(flows)<=0:raise ValueError('missing occupied face branch')
    delta=min(F/(8*max(F,g)) for F in flows)
    cap=min(base,delta/r)
    if not branch_budget(flows,g,r*cap)['admitted']:raise AssertionError('cap branch refusal')
    return cap

def same_horizon_tube(m,a,linear_certificate,local,rho=None,ambient_cap=None):
    """Consume the existing power-profile result and authenticated phase gains.
    No new authority: caller must supply independently checked original
    same-model coefficient/trace and exact orbit. Do not accept a synthetic
    linear certificate as original evidence.
    """
    from solar_steelman_history_clock import period_bounds
    if linear_certificate.get('status')!='CONDITIONAL_CONTRACTION' or not linear_certificate.get('contracting'):
        raise ValueError('strict power-profile prerequisite')
    profile=linear_certificate.get('power_profile')
    if not profile or len(profile)<2:raise ValueError('power profile missing')
    r0=q(local['r']);delay=q(local['delay'])
    lo,hi=map(q,period_bounds())
    lifted,T=periodic_slabs(local['slabs'],delay,lo,hi,len(profile))
    if 'weighted_slabs' in local:
        weighted,Tw=periodic_slabs(local['weighted_slabs'],delay,lo,hi,len(profile))
        if Tw!=T:raise ValueError('weighted horizon mismatch')
        up,down=map(q,(local['metric_up'],local['metric_down']))
        g=gains(weighted,delay,T,r0*down,initial_scale=up,forcing_scale=up,output_scale=down)
    else:g=gains(lifted,delay,T,r0)
    if ambient_cap is None:ambient_cap=branch_safe_cap(a,r0)
    h=model_bounds(m,a,ambient_cap,r0=r0)
    bc=max(v[4]+v[5] for v in lifted)
    params=(g['linear'],g['initial_history'],g['forcing'],r0,h['r'],h['Hratio'],h['Hrhs'],bc)
    if rho is None:
        z=choose_radius(linear_certificate['bound'],*params,ambient_cap)
    else:
        z=budget(linear_certificate['bound'],rho,*params);z['radius']=q(rho)
    z.update(periods=len(profile),horizon=T,ambient_cap=q(ambient_cap),
             branch_margin=min(h['branch']['margins']))
    z['admitted']=bool(z['admitted'] and h['admitted_branches'] and
                       z['ambient_radius']<=q(ambient_cap))
    return z

def fixture():
    assert ratio_jet(1,0,0,1)==(3,2,0)
    assert force_jet(2,0,0,(3,2,0))==(6,4,0)
    slabs=[(0,1,-2,2,1,0),(1,2,-1,3,0,1)]
    z,T=periodic_slabs(slabs,1,S.Rational(19,10),2,2)
    assert T==4 and len(z)==4
    assert z[2][2]==-1 and z[2][4]==1 and z[2][5]==1
    try:periodic_slabs(slabs[:1],1,S.Rational(19,10),2,2)
    except ValueError:pass
    else:raise AssertionError('incomplete period admitted')
    print('PASS rational Hessian primitives and uncertain-period coverage controls')
if __name__=='__main__':fixture()
