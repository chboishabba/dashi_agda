"""Signed total MHD boundary work on declared finite face/time chart.
Classical nonrelativistic ideal MHD + optional explicitly supplied
nonideal electromagnetic flux. No measured solar-wind or actual coupling.
"""
import sympy as S

def face(rho,v,p,B,normal,mu,gamma,nonideal=(0,0,0)):
    rho,p,mu,gamma=map(S.sympify,(rho,p,mu,gamma));v,B,n,R=map(S.Matrix,(v,B,normal,nonideal))
    if any(x.shape!=(3,1) for x in (v,B,n,R)) or any(x.is_real is not True for x in [*v,*B,*n,*R,rho,p,mu,gamma]) or rho.is_positive is not True or p.is_nonnegative is not True or mu.is_positive is not True or (gamma-1).is_positive is not True or S.simplify(n.dot(n)-1)!=0:
        raise ValueError('MHD face domain')
    E=-v.cross(B)+R
    kinetic=rho*v.dot(v)/2;enthalpy=gamma*p/(gamma-1)
    matter=(kinetic+enthalpy)*v.dot(n)
    em=E.cross(B).dot(n)/mu
    assert S.simplify(em-((B.dot(B)*v-v.dot(B)*B+R.cross(B)).dot(n)/mu))==0
    return dict(mass_flux=rho*v.dot(n),matter_flux=S.factor(matter),em_flux=S.factor(em),
                total_flux=S.factor(matter+em),physical_admission=False)

def boundary(rows):
    """Same fixed surface and time bins, positive outward sign. Total
    matter+EM signed flux is summed BEFORE positive inward/outward split.
    Net inward is not gross incident wave availability. No identification
    of plasma flow with the reduced shear-wave modes."""
    seen=set();incoming=outgoing=S.S.Zero;records=[]
    for row in rows:
        key=(row['face'],row['time'])
        if key in seen:raise ValueError('duplicate face/time')
        seen.add(key);A,h=map(S.sympify,(row['area'],row['dt']))
        if A.is_positive is not True or h.is_positive is not True:raise ValueError('face metric')
        r=face(**row['state']);w=S.factor(A*h*r['total_flux'])
        if w.is_nonnegative is True:outgoing+=w
        elif w.is_negative is True:incoming-=w
        else:raise ValueError('unresolved sign')
        records.append(dict(key=key,outward_work=w,**r))
    return dict(gross_net_face_inward=incoming,gross_net_face_outward=outgoing,
                signed_inward=incoming-outgoing,records=records,physical_admission=False)

def fixture():
    r=face(1,[0,0,-2],1,[1,0,0],[0,0,1],1,2)
    assert r['matter_flux']==-8 and r['em_flux']==-2 and r['total_flux']==-10
    a=dict(rho=1,v=[0,0,-2],p=1,B=[1,0,0],normal=[0,0,1],mu=1,gamma=2)
    b=dict(a,v=[0,0,1])
    z=boundary([dict(face='a',time=0,area=1,dt=1,state=a),dict(face='b',time=0,area=1,dt=1,state=b)])
    assert z['gross_net_face_inward']==10 and z['signed_inward']==S.Rational(13,2)
    print('PASS signed total MHD face work, disjoint matter and EM terms',flush=True)
if __name__=='__main__':fixture()
