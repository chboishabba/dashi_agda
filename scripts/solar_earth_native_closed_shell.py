"""Original SI l<=2 spherical shell + actual seven-edge closed cycle graph.

Parametric forward model; no selected frequency, excitation amplitude or
resource level is asserted. Reuses original pinned shell and trace.
The graph is a conditional closed-wire topology of the seven original
edges, not measured Earth contact/return impedance or full GIC model.
"""
import numpy as np
import sympy as S
from solar_earth_coarse_finite_access import original,herm,psd
from solar_earth_whole_system_atlas import modal_return

def incidence(edges):
    n=max(max(e) for e in edges)+1
    if len(set(edges))!=len(edges) or any(a==b or min(a,b)<0 for a,b in edges):raise ValueError('edge IDs')
    D=S.zeros(n,len(edges))
    for j,(a,b) in enumerate(edges):D[a,j]=-1;D[b,j]=1
    basis=D.nullspace()
    if not basis:raise ValueError('no return cycle')
    K=S.Matrix.hstack(*basis)
    assert D*K==S.zeros(n,K.cols)
    return D,K

def forward(ns,f,area,aspect,angle,volume,load,amplitudes,contact=None):
    """Whole closed loaded shell in donor RMS SI normalization.
    Source amplitudes in sqrt(W) global orthonormal modes.
    Load/contact are supplied passive matrices in physical branch ohms.
    """
    if min(f,area,aspect,volume)<=0 or not np.isfinite([f,area,aspect,angle,volume]).all():
        raise ValueError('geometry')
    A,B,C,Dm,Ss,Z,V=ns['shell'](f);T=ns['trace'](area,aspect,angle)
    D,K=incidence(ns['edges']);D=np.array(D,float);K=np.array(K,float)
    # Euclidean orthonormal basis is only coordinate choice, exact graph above.
    K=np.linalg.qr(K,mode='reduced')[0]
    kap,yg,R=ns['kappa'],ns['yg'],ns['R']
    ell=R*np.linalg.norm(T[:,:3],axis=1)/np.sqrt(1.5)
    if np.min(ell)<=0:raise ValueError('edge length')
    Rc=np.diag(1.68e-8*ell*ell/(volume*ell/ell.sum()))
    L=np.asarray(load,complex);Ct=np.zeros_like(Rc) if contact is None else np.asarray(contact,complex)
    if L.shape!=Rc.shape or Ct.shape!=Rc.shape or not psd(L) or not psd(Ct):raise ValueError('load/contact')
    a=np.asarray(amplitudes,complex)
    if a.shape!=(16,) or not np.isfinite(a).all():raise ValueError('modal amplitude')
    u=a/np.sqrt(kap);v=V@u;Zp=T@Z@T.T/kap+Rc+Ct
    i=K@np.linalg.solve(K.T@(Zp+L)@K,K.T@T@v)
    j=T.T@i/kap;e=v-Z@j;h=-yg*e-j;e1=A@e+B@h;h1=C@e+Dm@h
    def work(x,y):return float(np.vdot(x,y).real)
    inc=work(a,a);ref=kap*work(e1-u,e1-u);sheet=kap*work(e1,Ss@e1)
    soil=kap*yg*work(e,e);radial=kap*(work(e,h)-work(e1,h1))
    copper=work(i,Rc@i);contacts=work(i,Ct@i);useful=work(i,L@i)
    terminal=work(i,T@e);reaction=T@e-(Rc+Ct+L)@i
    if np.linalg.norm(D@i)>1e-9*max(1.,np.linalg.norm(i)) or np.linalg.norm(K.T@reaction)>1e-9*max(1.,np.linalg.norm(T@v)):
        raise ValueError('current return constraint')
    residual=inc-ref-sheet-soil-radial-copper-contacts-useful
    if abs(residual)>1e-8*max(inc,1e-30) or abs(terminal-copper-contacts-useful)>1e-8*max(inc,1e-30):
        raise ValueError('loaded work')
    if min(ref,sheet,soil,radial,copper,contacts,useful)<-1e-9*max(inc,1e-30):
        raise ValueError('negative loss')
    # The curl-free angular TM traces are exact potential differences;
    # a closed wire loop cancels these in the pinned angular chart.
    tm=T[:,[3,4,5,11,12,13,14,15]]
    if np.linalg.norm(K.T@tm)>1e-12*max(1.,np.linalg.norm(T)):
        raise ValueError('gradient-cycle mismatch')
    return dict(frequency_Hz=f,collector_area_m2=area,conductor_volume_m3=volume,
                cycle_dimension=K.shape[1],incident_W=inc,reflected_W=ref,ionosphere_W=sheet,
                soil_W=soil,radial_W=radial,copper_W=copper,contact_W=contacts,useful_W=useful,
                current_rms_A=float(np.linalg.norm(i)),residual_W=residual,physical_admission=False)

def fixture():
    ns=original();D,K=incidence(ns['edges']);assert D.shape==(6,7) and K.cols==2
    # One declared source on original shell; no optimized frequency.
    a=np.zeros(16,complex);a[0]=1
    r=forward(ns,.005,1e6,1.,0.,.01,np.eye(7),a)
    assert r['cycle_dimension']==2 and r['useful_W']>=0
    r=forward(ns,.005,1e6,1.,0.,.01,np.eye(7),a*0)
    assert r['useful_W']==0
    a*=0;a[3]=1
    r=forward(ns,.005,1e6,1.,0.,.01,np.eye(7),a)
    # TM open-field may mix via Hall shell, so no TM-source null assertion.
    assert abs(r['residual_W'])<1e-8
    print('PASS native SI shell closed-cycle source/return and source-off controls',flush=True)
if __name__=='__main__':fixture()
