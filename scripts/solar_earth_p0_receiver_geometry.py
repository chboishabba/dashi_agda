"""Geometry-derived receiver ports on the existing Maxwell complex.
Conditional cochain model, not a calibrated physical receiver or deployment.
"""
import numpy as np
from solar_earth_p0_terminal import terminal, herm
from factored_terminal import wave_terminal, witness


def ports(G,C,regions,specs):
    G,C=np.asarray(G),np.asarray(C)
    if G.ndim!=2 or C.ndim!=2 or C.shape[1]!=len(G) or len(regions)!=G.shape[1]:
        raise ValueError("complex support")
    if not np.array_equal(G,np.sign(G)) or np.any((G==1).sum(1)!=1) or np.any((G==-1).sum(1)!=1) or np.any(C@G):
        raise ValueError("oriented complex")
    columns=[]; ids=set()
    for spec in specs:
        key=spec["id"]; family=spec["family"]
        if key in ids: raise ValueError("duplicate port")
        ids.add(key)
        if family in ("ground","atmospheric"):
            # Explicit oriented contiguous path, from terminal to return.
            p=np.zeros(len(G)); start=prev=None
            for edge,sign in spec["path"]:
                if not isinstance(edge,int) or not 0<=edge<len(G) or sign not in (-1,1):
                    raise ValueError("invalid edge")
                row=sign*G[edge]; tail=int(np.argmin(row)); head=int(np.argmax(row))
                if prev is not None and tail!=prev: raise ValueError("disconnected path")
                if start is None: start=tail
                prev=head; p[edge]+=sign
            if start is None or start==prev: raise ValueError("distinct terminals required")
            pair=(regions[start],regions[prev])
            if family=="ground" and pair!=("ground","ground"): raise ValueError("ground return")
            if family=="atmospheric" and set(pair)!={"ground","air"}: raise ValueError("atmospheric return")
            target=np.zeros(G.shape[1]); target[start]=-1; target[prev]=1
            if not np.array_equal(G.T@p,target): raise ValueError("endpoint mismatch")
        elif family=="inductive":
            # A closed loop is the boundary of an explicitly supplied face chain.
            s=np.asarray(spec["surface"],float)
            if s.shape!=(len(C),) or not np.isfinite(s).all() or not np.array_equal(s,np.rint(s)):
                raise ValueError("surface chain")
            p=C.T@s
            if np.any(G.T@p): raise ValueError("loop not closed")
        else: raise ValueError("material/multiphase must reuse physical ports")
        if not np.any(p): raise ValueError("zero port")
        columns.append(p)
    if not columns: raise ValueError("no ports")
    B=np.column_stack(columns)
    return B,G.T@B


def compare(M,H,J,P,B,a,omega,L):
    # RMS/power-normalized complex phasors. SAME incident a across designs.
    M,H,J,P,B,a,L=map(np.asarray,(M,H,J,P,B,a,L))
    n=len(M)
    if any(x.shape!=(n,n) for x in (M,H,J)) or P.ndim!=2 or B.ndim!=2 or P.shape[0]!=n or B.shape[0]!=n or a.ndim!=2 or a.shape[0]!=P.shape[1] or L.shape!=(B.shape[1],)*2:
        raise ValueError("common support")
    if not all(np.isfinite(x).all() for x in (M,H,J,P,B,a,L)) or not np.isfinite(omega):
        raise ValueError("nonfinite")
    if not np.allclose(M,M.T) or not np.allclose(H,H.T) or not np.allclose(J,-J.T) or any(np.iscomplexobj(x) for x in (M,H,J,P,B)):
        raise ValueError("real storage/loss/exchange")
    if np.linalg.eigvalsh(M).min()<=0 or np.linalg.eigvalsh(H).min()<0 or np.linalg.eigvalsh(herm(L)).min()<0:
        raise ValueError("passive metrics")
    A=H-J+P@P.T+1j*omega*M
    F=2*P@a
    # Preserve full physical port coordinates, including redundant directions.
    rank=int(np.linalg.matrix_rank(B))
    if not rank: raise ValueError("zero support")
    t=wave_terminal(A,B,H,P,a)
    if t["status"]!="FACTORED_CONDITIONAL":
        raise ValueError("reopen unresolved operator")
    upper=t["source_cap"]
    x=np.linalg.solve(A+B@L@B.T,F); effort=B.T@x; current=L@effort
    outgoing=a-P.T@x
    natural=float(np.vdot(a,a).real-np.vdot(outgoing,outgoing).real)
    loss=float(np.vdot(x,H@x).real); load=float(np.vdot(effort,current).real)
    return dict(rank=rank,ideal_upper=upper,ideal_upper_kind="SOURCE_CAP_CONDITIONAL",
                ideal_projection_estimate=t["candidate_work"],terminal_numerical_rank=t["numerical_rank"],
                rank_certified=False,load_input=load,natural=natural,
                environmental_loss=loss,residual=natural-loss-load,
                outgoing=outgoing,state=x,physical_admission=False)


def causal_admittance(G,T,K,omega):
    G,T,K=map(np.asarray,(G,T,K))
    if G.ndim!=2 or K.ndim!=2 or G.shape[0]!=G.shape[1] or K.shape[0]!=K.shape[1] or T.shape!=(len(G),len(K)) or not all(np.isfinite(x).all() and not np.iscomplexobj(x) for x in (G,T,K)):
        raise ValueError("causal load shape")
    if any(not np.allclose(x,x.T) or np.linalg.eigvalsh(x).min()<=0 for x in (G,K)):
        raise ValueError("causal load metric")
    return G+T@np.linalg.solve(np.eye(len(K))+1j*omega*K,T.T)


def c3(A,B,S):
    # S signed/orthogonal state action; R cycles three physical port columns.
    A,B,S=map(np.asarray,(A,B,S))
    R=np.roll(np.eye(3),1,axis=0)
    if B.shape!=(len(A),3) or S.shape!=A.shape or not np.allclose(S.T@S,np.eye(len(A))) or not np.allclose(S@S@S,np.eye(len(A))):
        raise ValueError("C3 action")
    w=np.exp(2j*np.pi/3); V=np.array([[1,1,1],[1,w,w*w],[1,w*w,w]])/np.sqrt(3)
    intertwiner=np.linalg.norm(S@B-B@R)
    commutator=np.linalg.norm(S@A-A@S)
    return dict(intertwiner=intertwiner,commutator=commutator,modes=B@V,
                symmetry_admitted=bool(np.allclose(S@B,B@R) and np.allclose(S@A,A@S)),
                physical_admission=False)


def selftest():
    G=np.array([[-1,1,0], [0,-1,1], [1,0,-1]])
    C=np.array([[1,1,1]])
    specs=[dict(id="g",family="ground",path=[(0,1)]),
           dict(id="a",family="atmospheric",path=[(1,1)]),
           dict(id="l",family="inductive",surface=[1])]
    B,E=ports(G,C,["ground","ground","air"],specs)
    rng=np.random.default_rng(369); checks=0
    for _ in range(64):
        X=rng.normal(size=(3,3)); M=X.T@X+np.eye(3); H=np.eye(3); J=X-X.T
        P=rng.normal(size=(3,2)); a=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
        w=rng.uniform(.1,3); L=causal_admittance(np.eye(3),np.eye(3),np.eye(3),w)
        y=compare(M,H,J,P,B,a,w,L)
        assert np.array_equal(E[:,2],np.zeros(3)); checks+=1
        assert np.array_equal(E[:,0],G[0]); checks+=1
        assert abs(y["residual"])<1e-10; checks+=1
        assert 0<=y["load_input"]<=y["ideal_upper"]+1e-10; checks+=1
        assert y["natural"]<=np.vdot(a,a).real+1e-10; checks+=1
        z=compare(M,H,J,P,np.column_stack((B,B[:,0])),a,w,np.eye(4))
        assert z["rank"]==y["rank"] and np.isclose(z["ideal_upper"],y["ideal_upper"]); checks+=1
        assert np.isclose(compare(M,H,J,P,B,a*0,w,L)["load_input"],0); checks+=1
        R=np.roll(np.eye(3),1,axis=0)
        assert c3(2*np.eye(3)+R+R.T,np.eye(3),R)["symmetry_admitted"]; checks+=1
        assert not c3(np.diag([1.,2.,3.]),np.eye(3),R)["symmetry_admitted"]; checks+=1
        try: ports(G,C,["ground","ground","air"],[dict(id="bad",family="ground",path=[(0,1),(2,1)])])
        except ValueError: checks+=1
        else: raise AssertionError("disconnected port admitted")
    print(f"{checks}/{checks} conditional receiver geometry checks PASS")


if __name__=="__main__": selftest()


def family_sweep(G,C,regions,designs,scenarios,frequencies):
    """Compare fixed geometry and causal load over common incident support.
    Scenarios share state and incident-coordinate labels. Source traces and
    medium may differ; physical provenance of these inputs remains external.
    No spectral integration without separately supplied measure.
    """
    if not designs or not scenarios or not frequencies or len(set(frequencies))!=len(frequencies):
        raise ValueError("empty or duplicate frequency support")
    ref=scenarios[0]; names=tuple(ref["state_ids"]); incident_ids=tuple(ref["incident_ids"])
    if not names or len(set(names))!=len(names) or not incident_ids or len(set(incident_ids))!=len(incident_ids):
        raise ValueError("coordinate identity")
    # First len(G) state coordinates must be the common electric edge efforts.
    if len(names)<len(G) or tuple(names[:len(G)])!=tuple(("edge",i) for i in range(len(G))):
        raise ValueError("electric edge embedding")
    if len({s["id"] for s in scenarios})!=len(scenarios) or len({d["id"] for d in designs})!=len(designs):
        raise ValueError("duplicate scenario or design")
    for s in scenarios:
        if tuple(s["state_ids"])!=names or tuple(s["incident_ids"])!=incident_ids:
            raise ValueError("changed state or incident coordinate identity")
        if len(s["M"])!=len(names) or np.shape(s["P"])[1]!=len(incident_ids):
            raise ValueError("coordinate dimension")
        if len(s["incident"])!=len(frequencies):
            raise ValueError("incident frequency support")
        for a,b in zip(s["incident"],ref["incident"]):
            if not np.array_equal(a,b): raise ValueError("changed exogenous incident")
    results={}
    for d in designs:
        B0,E=ports(G,C,regions,d["ports"])
        B=np.vstack((B0,np.zeros((len(names)-len(G),B0.shape[1]))))
        rows=[]
        for s in scenarios:
            for w,a in zip(frequencies,s["incident"]):
                L=causal_admittance(*d["load"],w)
                y=compare(s["M"],s["H"],s["J"],s["P"],B,a,w,L)
                rows.append(dict(scenario=s["id"],omega=w,rank=y["rank"],
                                 ideal_upper=y["ideal_upper"],ideal_upper_kind=y["ideal_upper_kind"],
                                 ideal_projection_estimate=y["ideal_projection_estimate"],load_input=y["load_input"],
                                 natural=y["natural"],environmental_loss=y["environmental_loss"],
                                 residual=y["residual"]))
        results[d["id"]]=dict(endpoint_charge=E,rows=rows,physical_admission=False)
    return results


def reverse_target(A,B,F,target):
    """Single-frequency current-space inverse in existing terminal geometry.
    Target is load input, not net or useful output. No hardware realization
    of the witness claimed; common causal load must still be evaluated.
    """
    A,B,F=map(np.asarray,(A,B,F))
    if B.ndim!=2 or not np.isfinite(target) or target<0:
        raise ValueError("invalid target")
    Q,_,_=np.linalg.svd(B,full_matrices=False)
    rank=np.linalg.matrix_rank(B)
    if not rank: raise ValueError("zero support")
    Q=Q[:,:rank]
    Z,U,R,I,_,upper=terminal(A,Q,F)
    if target>upper:
        return dict(status="ABOVE_IDEAL_BOUND",ideal_upper=upper,physical_admission=False)
    alpha=0. if upper==0 else (target/upper)/(1+np.sqrt(max(0.,1-target/upper)))
    iq=alpha*I
    # Minimum Euclidean norm physical coordinate representative of Q iq.
    ip=np.linalg.lstsq(B,Q@iq,rcond=None)[0]
    x=np.linalg.solve(A,F-B@ip)
    work=float(np.vdot(B.conj().T@x,ip).real)
    return dict(status="CONDITIONAL_CURRENT_WITNESS",ideal_upper=upper,
                required_current=ip,state=x,load_input=work,
                loss_metric_current_norm=float(np.sqrt(max(0.,np.vdot(iq,R@iq).real))),
                physical_admission=False)


def reverse_wave_target(A,B,H,P,a,target):
    """Source-supported current inverse, including lossless directions.
    A and H must use the same reference wave normalization.
    Not a hardware or causal-load realization; floating rank is diagnostic.
    """
    t=wave_terminal(A,B,H,P,a)
    z=witness(A,B,2*np.asarray(P)@np.asarray(a),t,target)
    z.update(physical_admission=False,rank_certified=False)
    if t["status"]=="FACTORED_CONDITIONAL":
        z.update(source_cap=t["source_cap"],ideal_projection_estimate=t["candidate_work"])
    return z
