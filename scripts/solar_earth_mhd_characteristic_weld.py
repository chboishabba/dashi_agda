"""Power-normalized shear-Alfven characteristic boundary.
Uniform static ideal MHD background, transverse perturbation, planar
field-aligned face. Not full compressible solar-wind conversion.
"""
import sympy as S
from solar_earth_mhd_boundary_work import face

def characteristics(rho,B0,mu,area,v,b,n,reference=None):
    """n points into the selected tube. B0>0 parallel n. v,b transverse.
    Real instantaneous amplitudes sqrt(W), not RMS phasors.
    Keep both directed waves; reference mismatch changes their partition
    but never their signed net flux. No source inferred from net work."""
    rho,B0,mu,area=map(S.sympify,(rho,B0,mu,area));v,b,n=map(S.Matrix,(v,b,n))
    if any(x.is_positive is not True for x in (rho,B0,mu,area)) or any(x.shape!=(3,1) for x in (v,b,n)) or any(x.is_real is not True for x in [*v,*b,*n]) or S.simplify(n.dot(n)-1)!=0 or S.simplify(v.dot(n))!=0 or S.simplify(b.dot(n))!=0:
        raise ValueError('field-aligned transverse chart')
    va=B0/S.sqrt(mu*rho);z=area*rho*va
    ref=z if reference is None else S.sympify(reference)
    if ref.is_positive is not True:raise ValueError('wave reference')
    traction=-area*B0*b/mu
    a=(S.sqrt(ref)*v+traction/S.sqrt(ref))/2
    out=(S.sqrt(ref)*v-traction/S.sqrt(ref))/2
    inward=S.simplify(a.dot(a)-out.dot(out))
    E=-v.cross(B0*n+b)
    physical=S.simplify(area*E.cross(B0*n+b).dot(n)/mu)
    assert S.simplify(inward-physical)==0
    assert S.simplify(inward-v.dot(traction))==0
    return dict(incident=a.applyfunc(S.simplify),outgoing=out.applyfunc(S.simplify),
                inward_W=inward,characteristic_impedance=z,reference=ref,
                velocity=v,traction=traction,physical_admission=False)

def decode(a,b,ref):
    a,b=map(S.Matrix,(a,b));ref=S.sympify(ref)
    if a.shape!=b.shape or ref.is_positive is not True:raise ValueError('wave chart')
    return ((a+b)/S.sqrt(ref),S.sqrt(ref)*(a-b))

def project_pair(waves,frame):
    """Retain signed residual if supplied transverse frame is incomplete.
    For actual two-dimensional orthonormal tangent chart residual zero.
    """
    F=S.Matrix(frame);a,b=waves['incident'],waves['outgoing']
    if F.cols!=3 or F*F.T!=S.eye(F.rows):raise ValueError('orthonormal frame')
    P=F.T*F
    rem=(S.eye(3)-P)*a;remb=(S.eye(3)-P)*b
    aa,bb=F*a,F*b
    net=S.simplify(aa.dot(aa)-bb.dot(bb)+rem.dot(rem)-remb.dot(remb))
    assert S.simplify(net-waves['inward_W'])==0
    return dict(incident=aa,outgoing=bb,residual_in=rem,residual_out=remb,
                signed_residual_W=S.simplify(rem.dot(rem)-remb.dot(remb)))

def fixture():
    v=[1,0,0];b=[-1,0,0];n=[0,0,1]
    r=characteristics(1,1,1,1,v,b,n)
    assert r['incident']==S.Matrix(v) and r['outgoing']==S.zeros(3,1)
    x=characteristics(1,1,1,1,v,b,n,4)
    assert x['inward_W']==1 and x['outgoing']!=S.zeros(3,1)
    assert decode(x['incident'],x['outgoing'],4)==(S.Matrix(v),S.Matrix(v))
    y=characteristics(1,1,1,1,v,[0,0,0],n)
    assert y['inward_W']==0 and y['incident']!=S.zeros(3,1)
    assert project_pair(r,[[1,0,0],[0,1,0]])['signed_residual_W']==0
    assert project_pair(r,[[0,1,0]])['signed_residual_W']==1
    print('PASS signed transverse characteristic flux, mismatch and projection controls',flush=True)
if __name__=='__main__':fixture()
