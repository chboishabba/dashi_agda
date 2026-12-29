"""Analytic equatorial pullback controls, same smooth support as metric()."""
import numpy as np
from scipy.integrate import quad
from solar_earth_p0_flux_metric import metric,mesh

def main():
    taper=lambda z: np.sin(np.pi*(z-.12)/.72)**2
    exact_z=np.pi*quad(lambda z: taper(z)*(1-z*z)/z,.12,.84)[0]
    exact_x=2.5*np.pi*quad(lambda z: z*taper(z),.12,.84)[0]
    errors=[]
    for i in range(2,6):
        m=mesh(i); N,S,ds,w,faces,L,theta=metric(m,16)
        v=m[0]; z=m[7][faces,2]; area=m[5][faces]
        dtheta=1/(2*L*np.sqrt(L-1)); label=area*taper(z)/(np.sqrt(1-z*z)*dtheta)
        weight=np.column_stack([label*L,label/L]).ravel()
        qz=np.sum(weight*(N@v[:,2])**2); qx=np.sum(weight*(N@v[:,0])**2)
        assert np.max(abs(N@np.ones(len(v))))<1e-10
        assert np.allclose(N@v[:,0],S@v[:,0]) and np.allclose(N@v[:,2],-S@v[:,2])
        errors.append(np.abs([qz/exact_z-1,qx/exact_x-1]))
        print(i,qz,qx,errors[-1].tolist())
    assert np.all(np.diff(errors,axis=0)<0) and max(errors[-1])<.002
if __name__=='__main__':main()
