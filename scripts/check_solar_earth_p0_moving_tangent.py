"""Original moving radial-subcomplex tangent and donor-regime regression.

Manufactured reference only. Local CPU; no planetary calibration.
"""
import json
import numpy as np
from scipy.sparse import csr_matrix

from check_path_inertial import graph, fixture
from solar_earth_p0_path_current import chart, weak_check
from solar_earth_p0_conservative_transport import step, remap_directional
from solar_earth_p0_same_state import moving_directional_probe
from solar_earth_p0_path_inertial import advance, material_pencil_directional
from solar_earth_p0_entropy import energy, energy_directional, local_intensives_directional


def donor_controls():
    rng=np.random.default_rng(369)
    mass=np.array([1.2,2.,3.])
    charge=np.array([-1.,1.,0.])
    elements=np.array([[1,0,1],[0,1,1]])
    G=np.array([[-1.,1,0,0],[0,-1.,1,0],[0,0,-1.,1],[1,0,0,-1.]])
    worst=0.;checks=0
    for zero in (False,True):
        N=np.full((4,3),20.)+rng.uniform(-1.,1.,(4,3))
        P=rng.normal(size=(4,3,3))*N[:,:,None]*mass[None,:,None]
        U=np.full(4,30.)+rng.random(4)
        F=rng.uniform(-.7,.7,(4,3))
        if zero:F[0,0]=0.
        dN=rng.normal(size=N.shape);dP=rng.normal(size=P.shape)
        dU=rng.normal(size=U.shape);dF=rng.normal(size=F.shape)
        args=(mass,charge,np.zeros(3),elements,G)
        def actual(N,P,U,F):
            return step(N,P,U,*args[:4],args[4],F,np.zeros((3,0)),
                        np.zeros((4,0)),np.zeros_like(P),np.zeros(4),
                        stable_mix=True)
        # Positional order: m,charge,formation,elements,G,transfer, ...
        z=actual(N,P,U,F)
        t=remap_directional(N,P,mass,G,F,dN,dP,dF,U,dU)
        errs=[]
        for eps in (1e-3,1e-4):
            zz=actual(N+eps*dN,P+eps*dP,U+eps*dU,F+eps*dF)
            err=max(np.linalg.norm((zz[k]-z[k])/eps-t[dk])
                    for k,dk in (("P","dP"),("U","dU")))
            errs.append(float(err))
        assert errs[0]>0 and errs[1]<.21*errs[0],errs
        assert np.linalg.norm(t["dmixing_heat"])>0
        worst=max(worst,errs[1]);checks+=1
    return dict(checks=checks,max_fine_error=worst)


def moving_controls():
    rows,S,J,K=fixture(1)
    n=len(S);vertices,edges,ta,tb=graph()
    L,G,C0,C1=chart(rows,1,vertices,edges,n)
    C=np.r_[C0,C1];assert weak_check(K,L,G,C)<1e-11
    nv=len(vertices);N=np.full((nv,3),10.)
    # Genuine local EOS derivative at a nonuniform positive state.
    rng_eos=np.random.default_rng(369)
    Ne=N+rng_eos.uniform(-1.,1.,N.shape)
    Ee=.01*Ne+rng_eos.uniform(-.001,.001,Ne.shape)
    dNe=rng_eos.normal(size=Ne.shape)*.3
    dEe=rng_eos.normal(size=Ne.shape)*.003
    cc=np.full(3,1.5);theta=np.full(3,1e-8);ref=np.full(3,10.)
    eps_eos=.001
    base_energy=energy(Ne,Ee,np.ones(nv),cc,theta,ref)
    numerical=(energy(Ne+eps_eos*dNe,Ee+eps_eos*dEe,
                      np.ones(nv),cc,theta,ref)-base_energy)/eps_eos
    exact=energy_directional(Ne,Ee,np.ones(nv),cc,theta,ref,dNe,dEe)
    assert np.linalg.norm(numerical-exact)<3e-5*np.linalg.norm(exact)
    intensives=local_intensives_directional(Ne,Ee,np.ones(nv),cc,theta,ref,dNe,dEe)
    assert np.array_equal(exact,intensives["denergy"])

    mass=np.array([1.,2.,3.])*1e-8
    q=np.array([-1.,1.,0.])*1e-4
    momentum=np.zeros((nv,3,3))
    for i in range(nv):
        for species in range(3):
            velocity=.001*np.array((np.sin(.3*i+.2*species),
                                    np.cos(.1*i+.3*species),np.sin(.2*i)))
            momentum[i,species]=N[i,species]*mass[species]*velocity
    source=L[:,0].toarray().reshape(n,1)
    source*=1e-5/max(np.linalg.norm(source),1e-300)
    force=np.zeros((4,nv,3,3));force[:,0,0,0]=1e-10
    direction=np.zeros_like(force);direction[:,0,0,0]=1.
    # Same frozen original cell/pencil: analytical material derivative against
    # literal assembled finite difference, with nonuniform signed inventory.
    rng=np.random.default_rng(369)
    dN=rng.normal(size=N.shape)*.1
    other=np.zeros(K.shape[1]);e0=np.zeros(n);thermal=np.zeros(nv)
    common_args=((S,np.zeros_like(S),J),K,L,G,C,e0,N,momentum,thermal,
                 mass,q,np.zeros(3),np.array([[1,0,1],[0,1,1]]),
                 np.ones(nv),ta,tb,np.ones(len(edges)),
                 np.tile([0.,0.,1e-5],(nv,1)),np.full((nv,2),1e4),
                 1e-5,other)
    wave=dict(P=csr_matrix(source),R=csr_matrix(source*.5)@csr_matrix(source*.5).T,
              receiver_factor=csr_matrix(source*.5),incident=np.array([.01]),eta=.8)
    z0=advance(*common_args,wave=wave,frozen_only=True)
    eps=.125
    pert=list(common_args);pert[6]=N+eps*dN
    zp=advance(*pert,wave=wave,frozen_only=True)
    tangent=material_pencil_directional(N,dN,mass,q,np.ones(nv),G,L,
                                       ta,tb,np.ones(len(edges)),
                                       np.tile([0.,0.,1e-5],(nv,1)),
                                       np.full((nv,2),1e4),n)
    for key in ("M","A"):
        diff=zp[key]-z0[key]-eps*tangent["d"+key]
        error=np.linalg.norm(diff.data)
        expected=np.linalg.norm((eps*tangent["d"+key]).data)
        assert error < 2e-11*expected+1e-22,(key,error,expected)
    common=dict(base=(S,np.zeros_like(S),J),K=K,L=L,G=G,C=C,
        x=np.zeros(n),N=N,momentum=momentum,U=np.zeros(nv),
        other=np.zeros(K.shape[1]),entropy=N*.01,
        mass=mass,charge=q,formation=np.zeros(3),
        elements=np.array([[1,0,1],[0,1,1]]),volumes=np.ones(nv),
        tails=ta,heads=tb,area=np.ones(len(edges)),
        fields=np.tile([0.,0.,1e-5],(nv,1)),nu=np.full((nv,2),1e4),
        eos=(np.full(3,1.5),np.full(3,1e-8),np.full(3,10.)),
        source_ports=csr_matrix(source),
        source_frame_receipt="moving original edge0",
        state_frame_receipt="moving path radial fixture")
    arm=dict(receiver_factor=csr_matrix(source*.5),eta=.8,
        heat_schedule=np.zeros((4,nv,3)),
        material_force_schedule=force,
        cost_J={k:[0.,0.] for k in ("pump","maintenance","heat_handling","other")})
    out=moving_directional_probe(common,arm,np.full((4,1),.01),
                                 np.full(4,1e-5),direction,1e-6)
    rec=out["records"]
    assert len(rec)==3
    assert all(x["branch_crossings"]==0 for x in rec)
    assert all(x["zero_flux_edges"]==0 for x in rec)
    gaps=[x["endpoint_right_left_gap"]["field"] for x in rec]
    assert all(np.isfinite(g) for g in gaps) and gaps[0]>gaps[1]>gaps[2]>0,gaps
    norms=[x["nonlinear_field"]["tangent_metric"] for x in rec]
    assert min(norms)>0
    assert rec[0]["nonlinear_field"]["even_metric"]>0
    assert not out["tangent_certified"] and not out["restored_work_certified"]
    return dict(tangent_norms=norms,right_left_gaps=gaps,
                natural_work_tangent=[x["source_tangent_J"] for x in rec],
                field_remainder=[x["nonlinear_field"]["even_metric"] for x in rec],
                branch_crossings=[x["branch_crossings"] for x in rec])


def main():
    result=dict(scope="MOVING_RADIAL_REFERENCE_NO_PHYSICAL_ADMISSION",
                donor=donor_controls(),moving=moving_controls(),
                physical_admission=False,tangent_certified=False)
    print(json.dumps(result,indent=2))


if __name__=="__main__":main()
