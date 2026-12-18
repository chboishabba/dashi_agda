"""Original OCT P0.18 microscopic *fixture* current/energy/support derivative.
No physical PtMn3 calibration or independent metric stress inferred.
"""
import hashlib
import json
from pathlib import Path
import numpy as np

def main():
    name='check_oct369_p018_periodic_tunnel_stress.py'
    b=Path(__file__).with_name(name).read_bytes()
    pin='f87d3177861f4c61f924d5ed6d137870a13abb4a'
    if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()!=pin:raise ValueError('OCT source changed')
    import check_oct369_p018_periodic_tunnel_stress as m
    rows=[]
    for domain in (-1,1):
        for k in (np.array([.4,-.7,1.3]),np.array([.6,.8,-.2])):
            H=m.hsingle(k,domain)
            DH=np.zeros((3,6,6),complex)
            for a,b,R,d in m.BONDS:
                hop=.7*m.I2+1j*.15*m.sig(np.cross(m.AXIS,d))
                part=np.exp(1j*k@d)*hop
                for j in range(3):DH[j,2*a:2*a+2,2*b:2*b+2]+=1j*d[j]*part
            e,V=np.linalg.eigh(H);T=.6;mu=0.
            f=1/(1+np.exp((e-mu)/T));rho=(V*f)@V.conj().T
            Omega=-T*np.logaddexp(0,-(e-mu)/T).sum()
            energy=np.trace(rho@H).real;number=f.sum()
            entropy=-np.sum(f*np.log(f)+(1-f)*np.log1p(-f))
            np.testing.assert_allclose(Omega,energy-T*entropy-mu*number,atol=1e-12)
            # Unit charge/hbar model Peierls shift H(k-A).
            current=np.einsum('ab,jba->j',rho,DH).real
            h=1e-5
            def grand(A,epsilon=0.,strain=0.):
                # Independent strain vertex: identical all k data at epsilon=0.
                HH=m.hsingle(k-A,domain)+epsilon*strain*np.eye(6)
                return -T*np.logaddexp(0,-(np.linalg.eigvalsh(HH)-mu)/T).sum()
            fd=np.array([-(grand(h*q)-grand(-h*q))/(2*h) for q in np.eye(3)])
            np.testing.assert_allclose(current,fd,atol=1e-8,rtol=1e-7)
            strain_rows=[]
            for lam in (-2.,0.,3.):
                ds=(grand(np.zeros(3),h,lam)-grand(np.zeros(3),-h,lam))/(2*h)
                np.testing.assert_allclose(ds,lam*number,atol=1e-8)
                strain_rows.append(dict(independent_vertex=lam,grand_potential_derivative=float(ds)))
            # Original same-H tunnel derivatives, not a new support law.
            dtheta=.37;df,torque=m.hf(k,right=domain,d=1.,theta=dtheta)
            dref=(m.grand(k,right=domain,d=1+h,theta=dtheta)-m.grand(k,right=domain,d=1-h,theta=dtheta))/(2*h)
            np.testing.assert_allclose(df,dref,atol=1e-8)
            rows.append(dict(domain=domain,k=k.tolist(),energy=float(energy),grand=float(Omega),
                particle_number=float(number),current=current.tolist(),strain_alternatives=strain_rows,
                tunnel_body_force=-df,tunnel_support_reaction=df,angle_torque=-torque))
    print(json.dumps(dict(scope='original unfitted OCT P0.18 source only; physical strain, controller and full Hilbert stress remain unidentifiable',rows=rows,physical_paid=False),allow_nan=False))

if __name__=='__main__':main()
