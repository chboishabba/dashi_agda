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


def wave_stage(A,C,a,aerr,x,y,h,e):
    """Declared fixed passive generator including port loss; actual
    wave uncertainty enters the force and returned wave enclosure.
    Nominal a is a vector, aerr is a componentwise absolute radius."""
    C=np.asarray(C,object);a=list(map(q,a));aerr=list(map(q,aerr));h=q(h)
    if C.shape!=(len(x),len(a)) or len(aerr)!=len(a) or any(v<0 for v in aerr):raise ValueError('wave chart')
    ai=[I(v-r,v+r) for v,r in zip(a,aerr)]
    force=[2*sum((q(C[i,j])*ai[j] for j in range(len(a))),iv(0)) for i in range(len(x))]
    r=residual_step(A,force,x,y,h,e);m=[(q(u)+q(v))/2 for u,v in zip(x,y)]
    b=[sum((q(C[i,j])*m[i] for i in range(len(x))),F(0))-a[j] for j in range(len(a))]
    berr=[norm_upper(C[:,j])*r['midpoint_radius']+aerr[j] for j in range(len(a))]
    return dict(r,outgoing=b,outgoing_radius=berr)

def delayed_history(stages,down,up,field_radius=0,tube_radii=None):
    """Compose field and tube residuals through the actual directed delay
    queues. Initial queues are exact supplied binary samples. Each stage
    has nominal endpoints, A, C for mesh and each tube, actual fixed
    external incident sample, and optional independently bounded affine
    event residual. Generator boxes must enclose actual generators and
    be dissipative; no physical material history certificate asserted.
    """
    D=np.asarray(down,object);U=np.asarray(up,object)
    if D.ndim!=2 or U.shape!=D.shape or min(D.shape)<=0:raise ValueError('queue chart')
    D=np.vectorize(q,otypes=[object])(D);U=np.vectorize(q,otypes=[object])(U)
    dr=np.full(D.shape,F(0),object);ur=dr.copy()
    e=q(field_radius);z=[F(0)]*D.shape[1] if tube_radii is None else list(map(q,tube_radii))
    if len(z)!=D.shape[1] or min([e,*z])<0:raise ValueError('initial radii')
    rows=[];prev=None
    for s in stages:
        h=q(s['h']);outer=list(map(q,s['outer']));mesh=s['mesh'];tubes=s['tubes']
        if len(outer)!=len(z) or len(tubes)!=len(z):raise ValueError('tube history')
        if prev is not None:
            if list(map(q,mesh['x']))!=prev[0] or any(list(map(q,t['x']))!=v for t,v in zip(tubes,prev[1])):raise ValueError('disconnected nominal endpoints')
        fm=wave_stage(mesh['A'],mesh['C'],D[0],dr[0],mesh['x'],mesh['y'],h,e)
        tm=[wave_stage(t['A'],t['C'],[outer[j],U[0,j]],[0,ur[0,j]],t['x'],t['y'],h,z[j]) for j,t in enumerate(tubes)]
        if len(fm['outgoing'])!=len(z):raise ValueError('mesh ports')
        ev=q(mesh.get('event_radius',0))
        if ev<0:raise ValueError('event radius')
        # event_radius bounds exact affine event of nominal pre-event
        # endpoint minus recorded post-event endpoint. Homogeneous map
        # contractivity and event parameters are separate supplied premises.
        post=list(map(q,mesh.get('post_event',mesh['y'])))
        if len(post)!=len(mesh['y']):raise ValueError('event chart')
        if 'post_event' not in mesh and ev!=0:raise ValueError('missing event endpoint')
        e=fm['endpoint_radius']+ev;z=[t['endpoint_radius'] for t in tm]
        D=np.vstack((D[1:],[t['outgoing'][1] for t in tm]));dr=np.vstack((dr[1:],[t['outgoing_radius'][1] for t in tm]))
        U=np.vstack((U[1:],fm['outgoing']));ur=np.vstack((ur[1:],fm['outgoing_radius']))
        rows.append(dict(field_radius=e,tube_radii=z.copy(),down_radius=dr.copy(),up_radius=ur.copy()))
        prev=(post,[list(map(q,t['y'])) for t in tubes])
    return dict(rows=rows,field_radius=e,tube_radii=z,down=D,up=U,down_radius=dr,up_radius=ur,
                fixed_material_premise=True,nonlinear_history_enclosed=False,physical_admission=False)

def queue_fixture():
    C=np.array([[1]],object);Ct=np.array([[1,1]],object)
    A=structural_generator([[0]],[0],C);B=structural_generator([[0]],[0],Ct)
    def row(x,y,tx,ty,outer):
        return dict(h=1,outer=[outer],mesh=dict(A=A,C=C,x=[x],y=[y]),tubes=[dict(A=B,C=Ct,x=[tx],y=[ty])])
    # Exact rest, then an imperfect tube solve, then arrival at the
    # receiver one clock later. Error is retained, not reset.
    z=delayed_history([row(0,0,0,0,0),row(0,0,0,0,1),row(0,0,0,0,0)],[[0]],[[0]])
    assert z['rows'][0]['field_radius']==0
    assert z['rows'][1]['tube_radii'][0]>0 and z['rows'][1]['field_radius']==0
    assert z['rows'][2]['field_radius']>0
    print('PASS outward field residual through two directed flight queues',flush=True)
if __name__=='__main__':fixture();queue_fixture()
