"""Outward rational midpoint residual bound on declared dissipative
field charts. Fixed recorded material event history or supplied generator
boxes, not a validated nonlinear material/field trajectory.
"""
from fractions import Fraction as F
import numpy as np
from solar_material_interval import I,iv
from solar_event_rounding import q,sqrt_interval

def norm_upper(v):
    s=sum((max(abs(iv(x).lo),abs(iv(x).hi))**2 for x in v),F(0))
    return sqrt_interval(s,96)[1]

def residual_step(A,force,x,y,h,incoming_radius=0):
    """For each actual dissipative A in the supplied interval matrix,
    ||(I-h A/2)^-1||_2<=1 and Cayley nonexpansive. Residual of a
    proposed endpoint y bounds local solve error. A dissipativity
    premise must be verified separately, e.g. via skew-minus-Gram.
    """
    M=np.asarray(A,object);x=list(map(q,x));y=list(map(q,y));f=list(map(iv,force))
    h=q(h);e=q(incoming_radius);n=len(x)
    if M.shape!=(n,n) or len(y)!=n or len(f)!=n or h<=0 or e<0:raise ValueError('residual chart')
    mid=[(a+b)/2 for a,b in zip(x,y)]
    r=[iv(y[i]-x[i])-h*(sum((iv(M[i,j])*mid[j] for j in range(n)),iv(0))+f[i]) for i in range(n)]
    eps=norm_upper(r)
    return dict(residual=r,local_radius=eps,endpoint_radius=e+eps,
                midpoint_radius=e+eps/2,conditional_on_dissipativity=True)

def structural_generator(J,loss_diagonal,ports,ground=None):
    """Exact binary ingress skew and nonnegative diagonal/Gram losses.
    Columns of ports and ground are normalized loss factors. No rounded
    matrix product treated as exact skew-minus-Gram without checking."""
    J=np.asarray(J,object);n=len(J);d=list(map(q,loss_diagonal));C=np.asarray(ports,object)
    G=np.zeros((n,0),object) if ground is None else np.asarray(ground,object)
    if J.shape!=(n,n) or len(d)!=n or any(v<0 for v in d) or C.ndim!=2 or G.ndim!=2 or C.shape[0]!=n or G.shape[0]!=n:raise ValueError('structural chart')
    if any(q(J[i,j])!=-q(J[j,i]) for i in range(n) for j in range(n)):raise ValueError('non-skew ingress')
    A=np.empty((n,n),object)
    for i in range(n):
        for j in range(n):
            A[i,j]=q(J[i,j])-(d[i] if i==j else 0)-sum((q(B[i,k])*q(B[j,k]) for B in (C,G) for k in range(B.shape[1])),F(0))
    return A

def port_radius(C,midpoint_radius,incident_radius=0):
    """Frobenius norm upper, output b=C^T m-a."""
    return norm_upper(np.asarray(C,object).ravel())*q(midpoint_radius)+q(incident_radius)

def fixed_history(stages,initial_radius=0):
    """Compose residual bounds across a supplied recorded history.
    Each stage provides A,force,x,y,h and optional event residual;
    affine event homogeneous norm <=1 is a separate premise.
    Force boxes must already cover actual incident waves and other inputs.
    No silently reusing nominal force when wave queues differ."""
    e=q(initial_radius);rows=[]
    for s in stages:
        r=residual_step(s['A'],s['force'],s['x'],s['y'],s['h'],e)
        ev=q(s.get('event_radius',0))
        if ev<0:raise ValueError('event residual')
        e=r['endpoint_radius']+ev;rows.append(dict(r,event_radius=ev,post_event_radius=e))
    return dict(rows=rows,endpoint_radius=e,physical_admission=False,
                nonlinear_history_enclosed=False)

def fixture():
    A=structural_generator([[0,1],[-1,0]],[1,0],[[0],[1]])
    r=residual_step(A,[0,0],[1,0],[0,0],1)
    assert r['endpoint_radius']>=F(1,2)
    a=residual_step([[I(F(-2),F(-1))]],[0],[1],[0],1)
    assert a['local_radius']>=F(1,2)
    z=structural_generator([[0]],[1],np.zeros((1,0)))
    r=fixed_history([dict(A=z,force=[0],x=[3],y=[1],h=1)])
    assert r['endpoint_radius']==0
    print('PASS exact structural dissipativity and outward midpoint residual controls',flush=True)
if __name__=='__main__':fixture()
