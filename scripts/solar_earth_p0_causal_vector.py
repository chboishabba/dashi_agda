"""Passive time-domain realization of P0.36 reference, not physical admission.
No actuator law, modulation search, or physical source calibration.
"""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.constants import epsilon_0 as eps,mu_0 as mu,c
from scipy.sparse import coo_matrix,csr_matrix,block_diag,diags
from scipy.sparse.linalg import splu
from solar_earth_p0_vector_trace import vector_basis,magnetic,radial,RE
from solar_earth_p0_integrated_trace import modes,samples,R
SPEED_CEILING_M_S=c  # reference only, not measured Alfven speed

def flight_profile(rows,speed_m_s=SPEED_CEILING_M_S):
    """Characteristic line travel times, not a global numerical light cone."""
    ds=np.asarray([row['ds'] for row in rows],float)
    speed=np.broadcast_to(np.asarray(speed_m_s,float),ds.shape)
    if not np.isfinite(ds).all() or np.any(ds<=0) or not np.isfinite(speed).all() or np.any(speed<=0) or np.any(speed>c):
        raise ValueError('unadmitted characteristic speed or segment length')
    return speed,RE*ds/speed


class Assembly:
    def __init__(self,n):
        self.n=n;self.blocks=[];self.maps=[]
    def free(self,d):
        ix=np.arange(self.n,self.n+d);self.n+=d;return [(ix[i:i+1],np.ones(1)) for i in range(d)]
    def add(self,S,D,J,rows):
        assert S.shape==D.shape==J.shape==(len(rows),len(rows))
        self.blocks.append((S,D,J));self.maps.extend(rows)
    def finish(self):
        i=[];j=[];v=[]
        for k,(ix,val) in enumerate(self.maps):
            i.extend([k]*len(ix));j.extend(ix);v.extend(val)
        T=coo_matrix((v,(i,j)),shape=(len(self.maps),self.n)).tocsr()
        S,D,J=[(T.T@block_diag([b[k] for b in self.blocks],format='csr')@T).tocsc() for k in range(3)]
        assert S.diagonal().min()>0 and np.max(abs((J+J.T).data),initial=0)<1e-10
        return S,D,J

def radial_cell(d,k,sigma,te):
    # [u_left,u_right,v,aux...] with half-cell lumped tangential E.
    if te:
        S=np.diag([eps*d/2,eps*d/2,mu*d,mu*d/2,mu*d/2]);D=np.diag([sigma*d/2,sigma*d/2,0.,0.,0.]);J=np.zeros((5,5))
        J[0,3]=-k*d/2;J[1,4]=-k*d/2
    else:
        S=np.diag([eps*d/2,eps*d/2,mu*d,eps*d]);D=np.diag([sigma*d/2,sigma*d/2,0.,sigma*d]);J=np.zeros((4,4));J[2,3]=-k*d
    J[0,2]=-1;J[1,2]=1;J=J-J.T
    return S,D,J

def tube_cell(d,W,speed_m_s):
    # Paired capacitance/inductance scale fixes characteristic flight time.
    # W and .12 retain the reference impedance and loss, not plasma data.
    if not np.isfinite(speed_m_s) or not 0<speed_m_s<=c or not np.isfinite(d) or d<=0:
        raise ValueError('unadmitted characteristic speed or segment length')
    L=d*np.linalg.inv(W);C=d*W/2;S=block_diag([C,C,L]).toarray()*(RE/speed_m_s)
    D=block_diag([np.zeros((2,2)),np.zeros((2,2)),.12*L]).toarray()
    J=np.zeros((6,6));J[:2,4:]=-np.eye(2);J[2:4,4:]=np.eye(2);J=J-J.T
    return S,D,J

def assemble(rows,table,lmax,step,speed_m_s=SPEED_CEILING_M_S,material_cell=None,ground_model=None,return_ground=False):
    material_rows=[]; gradients=[]
    speeds,_=flight_profile(rows,speed_m_s)
    mm=modes(lmax);n=2*len(mm);a=Assembly(3*n);ground=(np.array([],int),np.array([],float));unit=lambda i:(np.array([i]),np.ones(1))
    ground_rows=None;ground_ids=np.array([],int)
    if ground_model is not None:
        from solar_earth_p0_ground_causal import validate
        Sg,Dg,Jg=validate(ground_model,n)
        # The first n ground coordinates are literally the atmosphere
        # lower tangential electric effort, not an independent drive.
        ground_rows=a.free(n)
        internal=a.free(len(Sg)-n)
        ground_ids=np.r_[[r[0][0] for r in ground_rows],[r[0][0] for r in internal]].astype(int)
        a.add(Sg,Dg,Jg,ground_rows+internal)
    elif return_ground:
        raise ValueError("no ground realization to return")
    for j,(l,m) in enumerate(mm+mm):
        prev=ground if ground_rows is None else ground_rows[j]
        for p,(lo,hi) in enumerate(((0.,60000.),(60000.,98000.),(98000.,150000.))):
            count=int(round((hi-lo)/step));d=(hi-lo)/count;nodes=[prev]+a.free(count-1)+[unit(p*n+j)]
            for i in range(count):
                z=lo+(i+.5)*d;sig=10**np.interp(z/1000,table[:,0],table[:,1]) if p<2 else 1e-300
                cell=radial_cell(d,np.sqrt(l*(l+1))/(RE+z),sig,j>=len(mm))
                local=nodes[i:i+2]+a.free(cell[0].shape[0]-2)
                a.add(*cell,local)
                if material_cell is not None and p==2:
                    if i==material_cell:
                        material_rows.append((z,d,local))
                        if j<len(mm):
                            if i==0: raise ValueError("need preceding radial cell")
                            k0=np.sqrt(l*(l+1))/(RE+z-d);k1=np.sqrt(l*(l+1))/(RE+z)
                            gradients.append((local[0][0][0],previous[3][0][0],local[3][0][0],-1/(k0*d),1/(k1*d)))
                    previous=local
            prev=nodes[-1]
    for row,speed in zip(rows,speeds):
        N=row['U'].T@vector_basis(row['xyz'][0],lmax)/R;T=row['Jhit'].T@vector_basis(row['xyz'][-1],lmax)/R
        ids=np.arange(2*n,3*n);end=lambda M:[(ids,v) for v in M]
        nodes=[end(N)]+[a.free(2) for _ in range(len(row['ds'])-1)]+[end(T)]
        for i,(d,W) in enumerate(zip(row['ds'],row['metric']*row['weight'])):
            a.add(*tube_cell(d,W,speed[i]),nodes[i]+nodes[i+1]+a.free(2))
    result=a.finish(),n
    if return_ground:
        if material_cell is not None:raise ValueError('use ground_model with existing material return ABI, or inspect ground separately')
        return (*result,dict(ground_ids=ground_ids,ground_surface_ids=ground_ids[:n]))
    if material_cell is None: return result
    if len(material_rows)!=n: raise ValueError("unresolved upper radial cell")
    ii=[];jj=[];vv=[]
    for j,(u,w0,w1,a0,a1) in enumerate(gradients):
        ii.extend((u,w0,w1));jj.extend((j,j,j));vv.extend((1.,a0,a1))
    grad=coo_matrix((vv,(ii,jj)),shape=(result[0][0].shape[0],len(gradients))).tocsr()
    if np.linalg.norm((result[0][2]@grad).data)>1e-10: raise ValueError("non-null radial gradient")
    return (*result,material_rows,grad)

def run(rows,table,lmax,step,speed_m_s=SPEED_CEILING_M_S):
    speeds,times=flight_profile(rows,speed_m_s)
    (S,D,J),n=assemble(rows,table,lmax,step,speeds);N=S.shape[0];ix=np.array([0,2*n]);P=csr_matrix((np.ones(2),(ix,np.arange(2))),shape=(N,2));Dtot=D+P@P.T
    # Congruence scaling avoids disparate SI storage magnitudes; not damping.
    C=diags(1/np.sqrt(S.diagonal()));M=(C@S@C).tocsc();H=(C@Dtot@C).tocsc();Q=(C@J@C).tocsc();F=2*(C@P).toarray();a=np.array([1.,.3j]);out=[]
    for f in (5.,7.83,14.3):
        w=2*np.pi*f;Y,_=magnetic(rows,lmax,w*RE/speeds);A=radial(table,lmax,f,step);A[-n:,-n:]+=Y;Ps=P[:3*n].toarray();ref=np.linalg.solve(A+Ps@Ps.T,2*Ps@a)
        b=F@a;z=splu((H-Q+1j*w*M).tocsc()).solve(b);x=C@z;v=x[:3*n];refl=a-P.T@x;work=np.vdot(a,a).real-np.vdot(refl,refl).real;loss=np.vdot(x,D@x).real
        err=abs(work-loss);assert err<1e-7
        out.append(dict(f=f,relative_trace_error=float(np.linalg.norm(v-ref)/np.linalg.norm(ref)),work_error=float(err),admission=float(work),reference_admission=float(np.vdot(a,a).real-np.vdot(a-Ps.T@ref,a-Ps.T@ref).real)))
    # Fixed source history, not a modulation or an excitation search.
    dt=.001;A=Q-H;fac=splu((M-dt*A/2).tocsc());B=M+dt*A/2;z=np.zeros(N);total=0.;err=0.;waveerr=0.;checks=0
    for k in range(20):
        incident=np.array([1.,0.]) if 3<=k<7 else np.zeros(2);source=F@incident
        y=fac.solve(B@z+dt*source);mid=(z+y)/2;xm=C@mid;loss=dt*(xm@(D@xm));outgoing=incident-P.T@xm;natural=dt*(incident@incident-outgoing@outgoing);delta=.5*(y@(M@y)-z@(M@z));err=max(err,abs(delta+loss-natural));waveerr=max(waveerr,abs(natural-dt*(mid@source-mid@(C@P@P.T@C@mid))));total+=natural-loss
        if k<3:assert np.count_nonzero(y)==0
        if k>=7:assert delta<=1e-10
        z=y;checks+=1
    closure=abs(total-.5*z@(M@z));assert max(err,waveerr,closure)<1e-8
    return dict(states=N,characteristic_speed_range_m_s=[float(speeds.min()),float(speeds.max())],flight_time_range_s=[float(times.sum(1).min()),float(times.sum(1).max())],frequency=out,time_steps=checks,max_step_work_error=float(err),wave_work_error=float(waveerr),history_work_error=float(closure))

def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('profile',type=Path);p.add_argument('receipt',type=Path);a=p.parse_args();inp=json.loads(a.input.read_text());coeff=inp['coeffs'] if isinstance(inp,dict) else inp;table=np.loadtxt(a.profile,delimiter=',',skiprows=1);out=[]
    for seg,step in ((24,1000.),(48,500.),(96,250.)):
        rows=samples(coeff,3,12,seg);r=run(rows,table,3,step);r.update(labels=len(rows),segments=seg,radial_step_m=step);out.append(r);a.receipt.write_text(json.dumps(dict(scope='BOUNDED_SPEED_CAUSAL_VECTOR_REFERENCE_NOT_PHYSICAL_ADMISSION',rows=out,physical_admission=False),indent=2)+'\n');print(json.dumps(r),flush=True)
if __name__=='__main__':main()
