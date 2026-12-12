"""Synthetic family comparisons; not Earth calibration or hardware dimensions."""
import numpy as np
from solar_earth_p0_receiver_geometry import family_sweep, ports


def main():
    G=np.array([[-1,1,0],[0,-1,1],[1,0,-1]])
    C=np.array([[1,1,1]]); regions=["ground","ground","air"]
    specs=[dict(id="g",family="ground",path=[(0,1)]),
           dict(id="a",family="atmospheric",path=[(1,1)]),
           dict(id="l",family="inductive",surface=[1])]
    designs=[dict(id=p[0]["id"] if len(p)==1 else "hybrid",ports=p,
                  load=(np.eye(len(p)),.4*np.eye(len(p)),np.eye(len(p))))
             for p in ([specs[0]],[specs[1]],[specs[2]],specs)]
    rng=np.random.default_rng(369); checks=0; worst=0.; nonadditive=0
    for _ in range(32):
        X=rng.normal(size=(4,4)); M=X.T@X+np.eye(4); H=np.eye(4); J=X-X.T
        P=rng.normal(size=(4,2)); frequencies=[.2,1.,3.]
        a=[rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)) for w in frequencies]
        s0=dict(id="baseline",state_ids=[("edge",i) for i in range(3)]+[("other",0)],
                incident_ids=["w0","w1"],incident=a,M=M,H=H,J=J,P=P)
        s1=dict(s0,id="material_variant",H=H*.7,P=P*1.1)
        ans=family_sweep(G,C,regions,designs,[s0,s1],frequencies)
        for i,h in enumerate(ans["hybrid"]["rows"]):
            rows=[ans[k]["rows"][i] for k in ("g","a","l")]
            assert all(h["ideal_projection_estimate"]+1e-10>=r["ideal_projection_estimate"] for r in rows); checks+=1
            assert all(0<=r["load_input"]<=r["ideal_upper"]+1e-10 for r in rows+[h]); checks+=1
            worst=max(worst,max(abs(r["residual"]) for r in rows+[h]))
            assert all(abs(r["residual"])<1e-10 for r in rows+[h]); checks+=1
            nonadditive+=int(abs(h["load_input"]-sum(r["load_input"] for r in rows))>1e-8)
        # Same loop cochain evaluates Faraday circulation on its face chain.
        B,_=ports(G,C,regions,[specs[2]]); e=rng.normal(size=3)
        assert np.allclose(B.T@e,C@e); checks+=1
        try: family_sweep(G,C,regions,designs,[s0,dict(s1,incident=[2*x for x in a])],frequencies)
        except ValueError as err: assert "changed exogenous" in str(err); checks+=1
        else: raise AssertionError("changed source admitted")
    assert nonadditive>0; checks+=1
    print(f"{checks}/{checks} family checks PASS; max ledger residual {worst:.3g}; nonadditive hybrid {nonadditive}/192")


if __name__=="__main__": main()
