"""Physical trace and transverse tensor propagation on supplied face support.
No invented density, damping, exterior field or material intervention.
Local planar normal stratification, zero tangential wavevector; oblique
background B is permitted, oblique wavevector and curvature are not paid.
RMS voltage waves, exp(+i omega t).
"""
import numpy as np
from scipy.constants import epsilon_0,mu_0
from scipy.linalg import expm,block_diag
from solar_earth_p0_multifluid import conductivity
from solar_earth_p0_whole_closure import admittance_component,slab_component,weld_components,H,norm
from solar_earth_p0_branch_network import network

def frame(Q):
    Q=np.asarray(Q,float)
    if Q.shape!=(3,3) or not np.isfinite(Q).all() or not np.allclose(Q.T@Q,np.eye(3),atol=1e-10) or not np.isclose(np.linalg.det(Q),1,atol=1e-10):
        raise ValueError("oriented physical frame")
    return Q

def tensor(B,sp,Q,omega):
    """Same 3-vector constitutive law; longitudinal current vanishes
    for a normal plane wave. No isotropization of Hall response.
    E_z = -Y_zz^-1 Y_zt E_t, Y_eff=P*Y P on the reopened field.
    """
    Q=frame(Q);B=np.asarray(B,float)
    if not np.isfinite(omega) or omega<=0:raise ValueError("frequency")
    Y=Q.T@conductivity(B,sp,omega)@Q+1j*omega*epsilon_0*np.eye(3)
    if abs(Y[2,2])<1e-14*max(norm(Y),1e-300):raise ValueError("unresolved longitudinal mode")
    P=np.vstack([np.eye(2),-Y[2:3,:2]/Y[2,2]])
    Yeff=Y[:2]@P
    if norm(P.conj().T@Y@P-Yeff)>1e-8*max(norm(Yeff),1e-300):raise ValueError("tensor Schur congruence")
    H((Yeff+Yeff.conj().T)/2,True)
    return Yeff,P,Y

def roots(Y):
    Y=H(Y,True);e,V=np.linalg.eigh(Y)
    if e.min()<=0:raise ValueError("positive reference admittance")
    return (V*np.sqrt(e))@V.conj().T,(V/np.sqrt(e))@V.conj().T

def transfer_scattering(T,Yref):
    """T maps (E,I) at left to right, I=(H_y,-H_x) along +z.
    At the right boundary the inward current is -I. Unit area;
    scaling both E and I by sqrt(area) preserves the same transfer.
    """
    T=np.asarray(T,complex);R,V=roots(Yref)
    if T.shape!=(4,4) or R.shape!=(2,2) or not np.isfinite(T).all():raise ValueError("transfer shape")
    plus=np.vstack([V,R]);minus=np.vstack([V,-R])
    A=np.column_stack([T@minus,-plus]);B=np.column_stack([-T@plus,minus])
    if np.linalg.cond(A)>1e12:raise ValueError("unresolved slab scattering")
    S=np.linalg.solve(A,B)
    return slab_component(S)

def tensor_slab(B,sp,Q,omega,length_m,Yref,max_pieces=2048):
    """Bounded transfer exponent per piece, composed as scattering
    rather than growing evanescent transfer products. No new damping.
    Reference admittance used for equilibration, not an actual load.
    """
    Yeff,P,Y=tensor(B,sp,Q,omega);R,V=roots(Yref)
    if not np.isfinite(length_m) or length_m<=0:raise ValueError("length")
    Z=1j*omega*mu_0*np.eye(2);zero=np.zeros((2,2))
    # Scaled generator: E'= -Z I; I'= -Yeff E.
    A=np.block([[zero,-R@Z@R],[ -V@Yeff@V,zero]])
    pieces=max(1,int(np.ceil(norm(A)*length_m/4)))
    if pieces>max_pieces:raise ValueError("reopen stiff/long tensor slab")
    T=block_diag(V,R)@expm(A*(length_m/pieces))@block_diag(R,V)
    S=transfer_scattering(T,Yref)["S"]
    def cascade(a,b):
        return network(block_diag(a,b),[0,1,6,7],
             np.block([[np.zeros((2,2)),np.eye(2)],[np.eye(2),np.zeros((2,2))]]))[0]
    # Binary composition; identical positive length pieces.
    out=None;k=pieces
    while k:
        if k&1:out=S if out is None else cascade(out,S)
        k//=2
        if k:S=cascade(S,S)
    return dict(**slab_component(out),pieces=pieces,longitudinal_lift=P,material_tensor=Y)

def spherical_trace(patches,lmax,interfaces,heights_m):
    """One physical spherical patch frame and area per trace.
    Spherical harmonic effort u=r E, hence sqrt(area)*E =
    sqrt(solid_angle)*basis@u. No inference of actual patch coverage.
    """
    from solar_earth_p0_vector_trace import vector_basis,RE
    n=2*lmax*(lmax+2);heights=np.asarray(heights_m,float)
    if len(heights)!=interfaces or not np.isfinite(heights).all() or min(RE+heights)<=0:raise ValueError("interfaces")
    trace=[];ports=[];seen=set();areas={}
    for p in patches:
        key=p["face_id"];j=p["interface"];Q=frame(p["frame"]);w=float(p["solid_angle_sr"])
        if not key or key in seen or not isinstance(j,int) or not 0<=j<interfaces or not np.isfinite(w) or w<=0:raise ValueError("face support")
        seen.add(key);areas[j]=areas.get(j,0.)+w
        if areas[j]>4*np.pi+1e-10:raise ValueError("overfull shell quadrature")
        x=Q[:,2];row=np.zeros((2,interfaces*n));row[:,j*n:(j+1)*n]=np.sqrt(w)*Q[:,:2].T@vector_basis(x,lmax)
        trace.append(row)
        # Normals are declared outward from this component. The trace
        # is for a spherical internal cut; caller owns both side orientation.
        sign=p["normal_sign"]
        if sign not in (-1,1):raise ValueError("orientation")
        ports.append(dict(face_id=key,area_m2=(RE+heights[j])**2*w,
                          normal=sign*x,axes=Q[:,:2],Yref=p["Yref"],support_id=p["support_id"]))
    if not trace:raise ValueError("empty trace")
    return np.vstack(trace),ports

def assemble_faces(components,links):
    """Connect declared SAME physical faces (2 tangent channels per port).
    Exact identity/provenance must be supplied by the mesh owner; numerical
    frame/area/metric checks are not a geometry authenticity proof.
    Leave all unpaired ports external, with their original IDs.
    """
    offsets=[];allports=[];pos=0
    for c in components:
        ps=c["ports"]
        if len(c["S"])!=2*len(ps):raise ValueError("face channels")
        for p in ps:
            allports.append((pos,p));pos+=2
        offsets.append(pos)
    occupied=set();connections={}
    for i,j in links:
        if i==j or min(i,j)<0 or max(i,j)>=len(allports) or i in occupied or j in occupied:raise ValueError("duplicate or invalid face link")
        a,p=allports[i];b,q=allports[j]
        if not p["face_id"] or not p["support_id"] or p["face_id"]!=q["face_id"] or p["support_id"]!=q["support_id"]:raise ValueError("unpaid common face")
        if min(p["area_m2"],q["area_m2"])<=0 or not np.isclose(p["area_m2"],q["area_m2"],rtol=1e-10,atol=0):raise ValueError("face area")
        P,Q=np.asarray(p["axes"],float),np.asarray(q["axes"],float);N,M=np.asarray(p["normal"],float),np.asarray(q["normal"],float)
        for X,n in ((P,N),(Q,M)):
            if X.shape!=(3,2) or n.shape!=(3,) or not np.allclose(X.T@X,np.eye(2)) or not np.allclose(X.T@n,0) or not np.isclose(np.linalg.norm(n),1):raise ValueError("face frame")
        if not np.allclose(N,-M,atol=1e-10):raise ValueError("opposite outward normal")
        O=Q.T@P;Ra,Va=roots(p["Yref"]);Rb,Vb=roots(q["Yref"])
        U=Rb@O@Va
        if not np.allclose(U.conj().T@U,np.eye(2),atol=1e-10):raise ValueError("reference metric mismatch: insert physical transformer")
        connections[(b,a)]=U;connections[(a,b)]=U.conj().T;occupied.update([i,j])
    ext=[k for i,(a,p) in enumerate(allports) if i not in occupied for k in (a,a+1)]
    internal=[k for k in range(pos) if k not in set(ext)];ix={k:i for i,k in enumerate(internal)}
    U=np.zeros((len(internal),len(internal)),complex)
    for (b,a),T in connections.items():U[ix[b]:ix[b]+2,ix[a]:ix[a]+2]=T
    out=weld_components(components,ext,U)
    out["ports"]=[p for i,(a,p) in enumerate(allports) if i not in occupied]
    return out

def open_shell(table,lmax,f,step,patches,R):
    """Existing radial owner, opened at 98 km. No invented 98–150 km
    vacuum continuation. PEC lower boundary remains a reference assumption.
    R is supplied physical receiving dissipation, not optimized unit load.
    """
    from solar_earth_p0_vector_trace import radial
    A=radial(table,lmax,f,step,upper_gap=False)
    C,ps=spherical_trace(patches,lmax,2,[60000.,98000.])
    Y=block_diag(*[p["Yref"] for p in ps])
    return dict(**admittance_component(A+R,C,Y,R),ports=ps)

def selftest():
    from scipy.constants import elementary_charge as q,proton_mass as mp,electron_mass as me
    from solar_earth_p0_branch_network import slab
    sp=np.array([[1e8,-q,me,.1],[1e8,q,mp,.1]])
    Q=np.eye(3);Yref=np.eye(2)/376.730313668
    # Circular eigenbasis; field-aligned tensor must recover the
    # independent specialized branch law in the same voltage convention.
    C=np.array([[1,1],[-1j,1j]])/np.sqrt(2);U=block_diag(C,C)
    checks=0
    for f in (.01,.1,1.,7.83,32.):
        for B in (1e-6,1e-5,5e-5):
            T=tensor_slab([0,0,B],sp,Q,2*np.pi*f,1000.,Yref)
            S,_=slab(B,sp,2*np.pi*f,1000.,Yref[0,0])
            expected=np.zeros((4,4),complex)
            for k in range(2):expected[np.ix_([k,k+2],[k,k+2])]=S[k]
            assert np.allclose(U.conj().T@T["S"]@U,expected,atol=1e-8);checks+=1
            # Oblique background field and same reopened longitudinal field.
            A,P,Y=tensor([B*.6,0,B*.8],sp,Q,2*np.pi*f)
            assert np.allclose((Y@P)[2],0,atol=1e-10);checks+=1
            assert np.allclose(P.conj().T@Y@P,A);checks+=1
    print(checks,"tensor-interface controls PASS")
if __name__=="__main__":selftest()
