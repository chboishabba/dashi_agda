"""Join original controller and known wall source on actual W110 carrier.
Not a full W96 packet: independent wall geometry remains missing.
"""
import argparse,hashlib,json
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.interpolate import CubicSpline
import sympy as S


def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def blob(p):
    b=Path(p).read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()


def weights(knots,k,derivative=False):
    x=list(map(lambda t:S.Rational(float(t)),knots));h=[b-a for a,b in zip(x,x[1:])];n=len(x);A=S.zeros(n);B=S.zeros(n)
    A[0,0]=-h[1];A[0,1]=h[0]+h[1];A[0,2]=-h[0]
    A[-1,-3]=-h[-1];A[-1,-2]=h[-2]+h[-1];A[-1,-1]=-h[-2]
    for i in range(1,n-1):
        a,b=h[i-1:i+1];A[i,i-1]=a;A[i,i]=2*(a+b);A[i,i+1]=b;B[i,i-1]=6/a;B[i,i]=-6/a-6/b;B[i,i+1]=6/b
    r=S.zeros(n,1);w=S.zeros(1,n);k=S.Rational(float(k))
    if derivative:
        assert k==x[0];r[0]=-h[0]/3;r[1]=-h[0]/6;w[0]=-1/h[0];w[1]=1/h[0]
    else:
        i=next(i for i in range(n-1) if x[i]<=k<=x[i+1]);d=h[i];u=(x[i+1]-k)/d;v=1-u;r[i]=d*d*(u**3-u)/6;r[i+1]=d*d*(v**3-v)/6;w[i]=u;w[i+1]=v
    # Independent banded transpose solve, no dense inverse.
    # Exact sparse Gaussian elimination on the original banded rows.
    M=[{j:A[j,i] for j in range(n) if A[j,i]} for i in range(n)];v=list(r)
    for i in range(n):
        p=next(j for j in range(i,n) if M[j].get(i,0));M[i],M[p]=M[p],M[i];v[i],v[p]=v[p],v[i]
        for j in range(i+1,n):
            if not M[j].get(i,0):continue
            f=M[j].pop(i)/M[i][i]
            for l,z in M[i].items():
                if l>i:M[j][l]=M[j].get(l,0)-f*z
            v[j]-=f*v[i]
    z=[S.S(0)]*n
    for i in reversed(range(n)):z[i]=(v[i]-sum(a*z[j] for j,a in M[i].items() if j>i))/M[i][i]
    w+=S.Matrix(1,n,z)*B
    assert all(sum(w[i]*(x[i]-x[0])**j for i in range(n))==(int(j==1) if derivative else (k-x[0])**j) for j in range(4))
    return w


def acquire(data,wall,ch,flat=False):
    cfg=json.loads(str(data['config']));clock=data['clock'];states=data['states'];kh=data['kh'];h=states[:,0,:,0];ht=(states[:,1,:,0]+states[:,2,:,0])/2
    old_spline=wall.CubicSpline
    def spline(x,y,*a,**kw):
        if flat and np.array_equal(x,clock):
            assert np.array_equal(y,h) or np.array_equal(y,ht)
            assert np.count_nonzero(y[0])==0
            return old_spline(x,y,*a,bc_type=((1,np.zeros_like(y[0])),'not-a-knot'),**kw)
        return old_spline(x,y,*a,**kw)
    calls=[];old_evolve=getattr(wall,'evolve',None);old_solve=wall.solve_ivp;old_coeff=wall.coefficient;old_ch=ch.coefficient
    @lru_cache(maxsize=32768)
    def cached(x):return old_ch(np.array(x,float))
    def coefficient(k):return cached(tuple(np.asarray(k,float))).copy()
    def evolve(k,ci,cells,end):
        assert np.array_equal(k,kh) and np.array_equal(ci,np.ones_like(kh)) and cells==cfg['cells'] and end==cfg['end']
        return clock,None,None,h,ht,None
    def observe(*a,**kw):
        sol=old_solve(*a,**kw);calls.append(sol);return sol
    try:
        wall.CubicSpline=spline;wall.evolve=evolve;wall.solve_ivp=observe;wall.coefficient=ch.coefficient=coefficient
        H=wall.History(**{k:cfg[k] for k in ('K','cells','nh','nodes','end')});assert len(calls)==1
        yield H,calls[0]
    finally:
        wall.CubicSpline=old_spline;wall.evolve=old_evolve;wall.solve_ivp=old_solve;wall.coefficient=old_coeff;ch.coefficient=old_ch


def run(path,wall,ch,ward,shear):
    pin=sha(path);assert pin=='775fd3d152a3822be7a86287115ab92a5f75d875d8e075cf471f547ff07bbaba','W110 original retained carrier required'
    with np.load(path,allow_pickle=False) as f:d={k:f[k] for k in f.files}
    assert str(d['scope'])=='bulk-only; not W96 source.npz' and np.count_nonzero(d['states'][0])==0
    cfg=json.loads(str(d['config']));k=cfg['mode_k'];mu=float(shear()+1);Q=d['rotation'].T@np.diag([0.,1.,-1.])@d['rotation'];clock=d['clock'];h=d['states'][:,0,:,0];kh=d['kh']
    from check_f8_nonzero_convolution import project
    from scipy.integrate import OdeSolution
    from scipy.integrate._ivp.rk import Dop853DenseOutput
    def enc(a):return dict(real=np.asarray(a).real.tolist(),imag=np.asarray(a).imag.tolist())
    def maximum(a):return float(np.max(abs(a)))
    for H,sol in acquire(d,wall,ch):
        seg=sol.sol.interpolants;restored=OdeSolution(sol.sol.ts,[Dop853DenseOutput(x.t_old,x.t,x.y_old.copy(),x.F.copy()) for x in seg]);times=np.unique(np.r_[clock,sol.sol.ts,(sol.sol.ts[:-1]+sol.sol.ts[1:])/2]);assert np.array_equal(restored(times),sol.sol(times))
        rows=[]
        for t in d['t']:
            T,C,R=ward.assemble(H,t,k,muS=mu,Qrot=Q);Ta,Ca,Ra=ward.assemble(H,t,k,muS=0.,Qrot=Q);E=project(Q,np.array([0.,0.,k]));He=ch.coefficient(np.array([k]))[0]*CubicSpline(kh,H.h(t))(k)*E;el=ward.elastic([0,0,k],He,t,mu)
            for a,b,e in zip((T,C,R),(Ta,Ca,Ra),el):np.testing.assert_array_equal(a,b+e)
            rows.append(dict(t=float(t),T=enc(T),C=enc(C),R=enc(R),T_nonelastic=enc(Ta),C_nonelastic=enc(Ca),R_nonelastic=enc(Ra),T_elastic=enc(el[0]),C_elastic=enc(el[1]),R_elastic=enc(el[2]),controller=enc(H.ctrl(t))))
        q=(weights(clock,clock[0],True)*S.Matrix([[S.Rational(float(z)) for z in row] for row in h])*weights(kh,k).T)[0];assigned=CubicSpline(kh,H.ht(1.))(k);actual=CubicSpline(kh,H.h(1.,1))(k);np.testing.assert_allclose(float(q),actual,rtol=1e-8,atol=1e-40)
        E=project(Q,np.array([0.,0.,k]));c=ch.coefficient(np.array([k]))[0];Hd=c*float(q)*E;Td,Cd,Rd=ward.elastic([0,0,k],Hd,1.,mu)
        assert assigned==0 and q!=0 and maximum(Cd)>0
        assert all(maximum(np.array(rows[0][name]['real'])+1j*np.array(rows[0][name]['imag']))==0 for name in ('T','C','R','controller'))
        dn_t=Cd+Cd.T;assert np.count_nonzero(dn_t)>0
        out=dict(bulk_sha256=pin,config=cfg,muS=mu,controller_dense_segments=len(seg),dense_roundtrip_clocks=len(times),rows=rows,initial_elastic=dict(assigned_h_t=float(assigned),actual_h_t=float(q),actual_h_t_nonzero=True,actual_h_t_sha256=hashlib.sha256(str(q).encode()).hexdigest(),T_t_max=maximum(Td),C_t_max=maximum(Cd),R_t_max=maximum(Rd),normal_wall_demand_t_max=maximum(dn_t),T_t=enc(Td),C_t=enc(Cd),R_t=enc(Rd)),source_admission=False,physical_admission=False)
    with_flat=[]
    for H,sol in acquire(d,wall,ch,flat=True):
        np.testing.assert_allclose(H.h(clock),h,rtol=1e-13,atol=1e-15)
        np.testing.assert_allclose(H.ht(clock),(d['states'][:,1,:,0]+d['states'][:,2,:,0])/2,rtol=1e-13,atol=1e-15)
        assert np.count_nonzero(H.h(1.,1))==np.count_nonzero(H.ht(1.,1))==0
        for t in d['t']:
            T,C,R=ward.assemble(H,t,k,muS=mu,Qrot=Q);Ta,Ca,Ra=ward.assemble(H,t,k,muS=0.,Qrot=Q);E=project(Q,np.array([0.,0.,k]));He=ch.coefficient(np.array([k]))[0]*CubicSpline(kh,H.h(t))(k)*E;el=ward.elastic([0,0,k],He,t,mu)
            for a,b,e in zip((T,C,R),(Ta,Ca,Ra),el):np.testing.assert_array_equal(a,b+e)
            with_flat.append(dict(t=float(t),T=enc(T),C=enc(C),R=enc(R),T_nonelastic=enc(Ta),C_nonelastic=enc(Ca),R_nonelastic=enc(Ra),T_elastic=enc(el[0]),C_elastic=enc(el[1]),R_elastic=enc(el[2]),controller=enc(H.ctrl(t))))
        out['flat_start']=dict(rows=with_flat,controller_dense_segments=len(sol.sol.interpolants),h_initial_derivative=0.,ht_initial_derivative=0.,source_wall_demand_initial_derivative=0.,scope='changed history interpolation; recomputed original controller and wall sources; bulk must be regenerated before join')
    # Exact signed trace receiver before adding the independent wall geometry.
    def exact(a,key,part):return np.vectorize(lambda x:F(float(x)),otypes=[object])(np.array(a[key][part]))
    def receiver(T,C):return C+3*T-np.trace(T)*np.eye(4,dtype=int)
    def norm(A):return float(max(abs(x) for x in A.flat))
    def split(a):
        rr={}
        for part in ('real','imag'):
            T,C,Ta,Ca,Te,Ce=[exact(a,key,part) for key in ('T','C','T_nonelastic','C_nonelastic','T_elastic','C_elastic')]
            total=receiver(T,C);non=receiver(Ta,Ca);el=receiver(Te,Ce);seam=receiver(T-Ta-Te,C-Ca-Ce)
            assert np.array_equal(total,non+el+seam)
            rr[part]=dict(total=norm(total),nonelastic=norm(non),rounded_elastic=norm(el),sum_rounding=norm(seam))
        return rr
    out['trace_receiver']=[dict(t=a['t'],**split(a)) for a in rows]
    assert sha(path)==pin;return out


def main():
    p=argparse.ArgumentParser();p.add_argument('--bulk',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    import check_f8_original_retarded_all_sector as owner
    import check_f8_full_band_wall_controller as wall
    import check_f8_characteristic_history as ch
    import check_f8_full_band_ward_attachment as ward
    from check_f8_material_clock_controller import source_shear_bound
    assert blob(owner.__file__)=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins()
    out=run(a.bulk,wall,ch,ward,source_shear_bound);a.output.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
