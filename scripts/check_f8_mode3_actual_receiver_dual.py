"""Source-pinned finite mode3 actual-stage and dual parity, no physical promotion."""
import hashlib
from pathlib import Path
import numpy as np
from check_f8_mode3_receiver_dual import reverse_rk,receiver_row,clock,coefficients
from ksw668_f8_tt_multipole import stage,enforce
from ksw668_f8_fv_source_flux import exact_cell_averages
from ksw668_f8_weak_source import weak_source
from warp_stage_adjoint import transpose

PINS={
    'ksw668_f8_tt_multipole.py':'28f114fa2fd364a8569f04a7e2ace15e45ffe980',
    'ksw668_f8_fv_source_flux.py':'dec4e79e3a4899952a5deceb786324bc0745982c',
    'ksw668_f8_weak_source.py':'69f35c6569667034214035d810dee06251a6d2ad',
    'warp_stage_adjoint.py':'9b9adec4987e28f564c053fcca511616510ae224',
    'check_f8_mode3_receiver_dual.py':'8064462c1af446ef9ae848acf9452d416f813c34',
}
def run():
    for name,want in PINS.items():
        data=Path(__file__).with_name(name).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==want,name
    dr,dy,dt,eps=.008,.012,.0003,.04;ny,nr=7,13
    cp=np.zeros((3,nr));cm=cp.copy();j=np.arange(1,nr)
    for q,d in enumerate((3,7,11)):
        den=(j+.5)**d-(j-.5)**d
        cp[q,1:]=d*(j+.5)**(d-1)/den
        cm[q,1:]=d*(j-.5)**(d-1)/den
    def rhs(x,T,s):
        v,b,a=coefficients(T);x=x.copy();out=np.empty_like(x)
        enforce(*x,v,a,s,3);stage(*x,*out,dr,dy,b,v,a,s,cp,cm,3)
        return out
    def step(x,T,s):
        y=x+dt*rhs(x,T,s);z=.75*x+.25*(y+dt*rhs(y,T+dt,s))
        return (x+2*(z+dt*rhs(z,T+dt/2,s)))/3
    trans=lambda z,b,v:transpose(z,dr,dy,b,v,3)
    zero=np.zeros((3,3,ny,nr));rng=np.random.default_rng(1547)
    count=0
    for source in (exact_cell_averages(eps,np.arange(nr)*dr,dr),weak_source(eps,np.arange(nr)*dr,dr)):
        # Use the actual pulse and exact original stage; not the production domain/time.
        T0=clock(1)+.025;X=[zero.copy()]
        for i in range(3):X.append(step(X[-1],T0+i*dt,source))
        err=rng.normal(size=zero.shape);err[...,-1]=0
        y=rng.normal(size=zero.shape);y[...,-1]=0
        v,b,a=coefficients(T0)
        np.testing.assert_allclose(np.vdot(rhs(err,T0,source)-rhs(zero,T0,source),y),
            np.vdot(err,trans(y,b,v)),rtol=1e-10,atol=1e-8)
        for q in range(3):
            for k in ('E4','E5','E4_tangent','E5_tangent'):
                row=lambda i:receiver_row(i-2,k,q,.065,eps,dr,dy,dt,1/coefficients(T0+2*dt)[1],coefficients(T0+i*dt)[0],ny,nr) if i in (1,2,3) else 0.
                direct=sum(np.vdot(row(i),X[i]) for i in (1,2,3))
                lam=row(3);g=np.zeros_like(source)
                for i in (2,1,0):
                    lam,dg=reverse_rk(lam,T0+i*dt,dt,coefficients,trans,dy)
                    g+=dg;lam+=row(i)
                scale=max(1e-20,abs(direct),np.sum(abs(g*source)))
                assert abs(np.sum(g*source)-direct)<1e-9*scale+1e-12,(q,k,direct,np.sum(g*source))
                count+=1
    print('PASS actual original mode3 stage, FV and weak source, RK dual rows',count,flush=True)
if __name__=='__main__':run()
