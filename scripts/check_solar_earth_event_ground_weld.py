"""Manufactured regressions for reopened ground and temporal source support.
No physical model, observation or acceptance implied.
"""
import numpy as np
from pathlib import Path
from solar_earth_p0_vector_trace import radial,radial_ground
from solar_earth_p0_whole_cut import aligned
from solar_earth_p0_event_support import union

def main():
    assert union([(0,2),(1,3),(4,5)])==[[0,3],[4,5]]
    samples=[dict(start=0,end=1,source_id="fixture:a",vector=[2.,0.]),
             dict(start=1,end=2,source_id="fixture:b",vector=[0.,2.])]
    z=aligned([[0,2]],samples,np.eye(2))
    assert np.allclose(z["resolved_energy_second_moment"],[[2,2],[2,2]])
    assert np.allclose(z["within_window_reference_moment"],[[2,-2],[-2,2]])
    assert np.allclose(z["piecewise_reference_energy_second_moment"],4*np.eye(2))
    assert z["physical_subsample_covariance"] is None
    # Original atmosphere profile, not an invented ground calibration.
    table=np.loadtxt(Path("Artifacts/solar-earth-supplemental-20261202/nickolaenko_galuk_hayakawa_2016_table1.csv"),delimiter=",",skiprows=1)
    n=6
    for f in (7.83,14.3):
        old=radial(table,1,f,1000.,upper_gap=False)
        g=radial_ground(table,1,f,1000.,np.eye(n)*1e12)
        assert np.linalg.norm(g["admittance"]-old)/np.linalg.norm(old)<1e-6
        assert g["work_residual"]<1e-7
        g=radial_ground(table,1,f,1000.,np.eye(n)*(1.+1j))
        assert g["work_residual"]<1e-7
        assert not g["physical_admission"]
    print("event support/ground regression controls PASS (reference only)")
if __name__=="__main__":main()
