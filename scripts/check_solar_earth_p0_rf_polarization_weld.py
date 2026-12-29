"""Original signed nonlinear dielectric RF-port weld, on the same
Maxwell/multifluid/entropy path; manufactured reference, NOT Earth admission.

Reuses the existing graph, radial fixture, original nonlinear midpoint and
five-arm same-state ledger. No new Maxwell model, physical actuator fit or CI.
"""
import json
import numpy as np
from scipy.sparse import csr_matrix
from check_path_inertial import graph,fixture
from solar_earth_p0_path_current import chart,weak_check
from solar_earth_p0_same_state import paired_history,matched_pumping_history
from solar_earth_p0_entropy import midpoint_polarized,midpoint_polarized_directional
from solar_earth_p0_path_inertial import advance,velocity_trace

def check():
    rows,S,J,K=fixture(1)
    n=len(S);vertices,edges,tails,heads=graph()
    L,G,C0,C1=chart(rows,1,vertices,edges,n)
    C=np.r_[C0,C1]
    assert weak_check(K,L,G,C)<1e-11
    nv=len(vertices)
    N=np.full((nv,3),10.)
    mass=np.array([1.,2.,3.])*1e-8
    charge=np.array([-1.,1.,0.])*1e-4
    def source_edge(edge,scale):
        v=L[:,edge].toarray().reshape(n,1)
        v*=scale/max(np.linalg.norm(v),1e-300)
        return csr_matrix(v)
    natural=source_edge(0,1e-5)
    rf=source_edge(1,1e-5)
    T=natural*1000.
    p0=np.array([.003])
    a0=np.array([1.5])
    common=dict(base=(S,np.zeros_like(S),J),K=K,L=L,G=G,C=C,
        x=np.zeros(n),N=N,momentum=np.zeros((nv,3,3)),U=np.zeros(nv),
        other=np.zeros(K.shape[1]),entropy=N*.01,
        mass=mass,charge=charge,formation=np.zeros(3),
        elements=np.array([[1,0,1],[0,1,1]]),
        volumes=np.ones(nv),tails=tails,heads=heads,
        area=np.ones(len(edges)),fields=np.tile([0.,0.,1e-5],(nv,1)),
        nu=np.full((nv,2),1e4),
        eos=(np.full(3,1.5),np.full(3,1e-8),np.full(3,10.)),
        source_ports=natural,controller_ports=rf,
        polarization=dict(trace=T,state=p0,a0=a0,
                          eta=np.array([1.]),beta=np.array([.2])),
        state_frame_receipt="original check_path_inertial.graph/lmax=1",
        source_frame_receipt="original chart L natural edge0 RF edge1")
    dt=np.full(4,1e-5)
    incident=np.full((4,1),.01)
    costs={key:[0.,0.] for key in ("pump","maintenance","heat_handling","other")}
    arm=dict(receiver_factor=natural*.5,eta=.8,
        material_force_schedule=np.zeros((4,nv,3,3)),
        heat_schedule=np.zeros((4,nv,3)),
        rf_schedule=np.array([[0.],[.01],[-.006],[.005]]),
        polarization_schedule=np.array([[1.5],[1.6],[1.45],[1.55],[1.5]]),
        cost_J=costs)
    out=matched_pumping_history(common,arm,incident,dt,2,costs)
    assert len(out["arms"])==5 and len(out["interaction_history"])==5
    no=out["arms"]["neither"]
    natural_only=out["arms"]["natural_only"]
    both=out["arms"]["both"]
    off=out["arms"]["pump_off"]
    assert no["modulation_work_J"]==0.
    assert natural_only["modulation_work_J"]==0.
    assert no["controller_actuator_charge_J"]==0.
    assert both["modulation_actuator_charge_J"]>0.
    assert both["controller_actuator_charge_J"]>0.
    assert both["polarization_relaxation_J"]>=0.
    assert both["max_polarization_identity_error_J"]<1e-14
    for x in out["arms"].values():
        assert abs(x["energy_balance_J"])<1e-12
        assert abs(x["leakage_identity_error_J"])<1e-12
        assert x["restoration_residuals"]["polarization_state"]>0.
    assert off["history"][-1]["constitutive_parameter"]==[1.45]
    assert off["history"][-1]["rf_incident"]==[0.]
    assert both["history"][-1]["constitutive_parameter"]==[1.5]
    assert both["history"][-1]["rf_incident"]==[.005]
    assert (out["arms"]["natural_only"]["history"]==
            out["arms"]["natural_only"]["history"])
    assert not out["physical_admission"] and not out["restoration_certified"]
    assert not out["best_passive_certified"]
    # Same implicit constitutive root: independent centered finite differences
    # on a moving Maxwell/material chart, not the frozen oscillator alone.
    wave=dict(P=natural,R=(natural*.5)@(natural*.5).T,
              receiver_factor=natural*.5,incident=np.array([.01]),eta=.8)
    p=advance(common["base"],K,L,G,C,common["x"],N,
        common["momentum"],common["U"],mass,charge,
        common["formation"],common["elements"],common["volumes"],
        tails,heads,common["area"],common["fields"],common["nu"],
        dt[0],common["other"],entropy=(common["entropy"],*common["eos"]),
        wave=wave,material_force=arm["material_force_schedule"][0],
        external_heat=arm["heat_schedule"][0],retain_pencil=True)["pencil"]
    from scipy.sparse import csr_matrix as sparse
    W=velocity_trace(N,np.ones(nv),G,tails,heads,np.ones(len(edges)))
    f=p["external_force"]
    c,theta,ref=common["eos"]
    polar=dict(common["polarization"],a1=np.array([1.6]))
    dpolar=np.array([.3]);da1=np.array([.5])
    analytic=midpoint_polarized_directional(
        p["M"],p["A"],p["pre"],n,W,G,N,common["entropy"],
        np.ones(nv),c,theta,ref,dt[0],f,polar,
        sparse(p["M"].shape),sparse(p["A"].shape),
        np.zeros_like(p["pre"]),sparse(W.shape),
        np.zeros_like(N),np.zeros_like(N),np.zeros_like(f),
        dpolar,np.zeros_like(dpolar),da1)
    errors=[]
    for eps in (.01,.001):
        def shifted(sign):
            model=dict(polar,state=p0+sign*eps*dpolar,
                       a1=np.array([1.6])+sign*eps*da1)
            _,_,_,z=midpoint_polarized(
                p["M"],p["A"],p["pre"],n,W,G,N,common["entropy"],
                np.ones(nv),c,theta,ref,dt[0],f,model)
            return z["state"]
        fd=(shifted(1)-shifted(-1))/(2*eps)
        err=float(np.linalg.norm(fd-analytic["dpolarization"]))
        errors.append(err)
    assert errors[1]<errors[0] and errors[1]<1e-7,errors
    assert abs(analytic["differentiated_energy_identity_error_J"])<1e-12
    return dict(polarization_root_derivative_errors=errors,scope="ORIGINAL_RADIAL_NONLINEAR_RF_MEMORY_NOT_PLANETARY_ADMISSION",
        arms={k:dict(natural_J=z["natural_J"],
             controller_J=z["controller_J"],
             modulation_work_J=z["modulation_work_J"],
             polarization_relaxation_J=z["polarization_relaxation_J"],
             energy_balance_J=z["energy_balance_J"],
             max_polarization_identity_error_J=z["max_polarization_identity_error_J"],
             restoration=z["restoration_residuals"],
             external_cost_J=z["external_cost_J"])
             for k,z in out["arms"].items()},
        physical_admission=False,restoration_certified=False,
        best_passive_certified=False,decision="UNKNOWN")

if __name__=="__main__":
    print(json.dumps(check(),indent=2))
