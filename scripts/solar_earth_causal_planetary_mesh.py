"""Planetary-receiver-first causal finite-state interface.

Reuse native Whitney material geometry and original three-species event.
Thin shear-Alfven mass/spring network, explicit two-way delay queues,
physical tangent boundary trace; no extraction load or antenna selected.
Dense midpoint inside each subsystem is a finite semidiscrete diagnostic,
NOT the existing indexed light-cone acceptance or a global MHD solution.
"""
import numpy as np
from scipy.linalg import block_diag, solve
from solar_spherical_material_weld import construct, assembly_mesh
from solar_spherical_geometry import geometry
from solar_population_event import MASS, CHARGE, reaction, event

def finite(a):
    a=np.asarray(a,float)
    if not np.isfinite(a).all():raise ValueError('nonfinite state')
    return a

def boundary_trace(radii,level,model,outer=True):
    """Mean tangential Whitney trace on each actual boundary triangle.
    The constant face approximation has a retained tangential variation
    defect relative to the full trace; not exact continuum surface flux.
    Port units sqrt(S*m²) times V/m, normalized to sqrt(W).
    """
    xyz,s,m,d=assembly_mesh(tuple(radii),level)
    me,mb=model['energy_masses'];N=model['generator'].shape[0]
    radius=radii[-1] if outer else radii[0];out=[];faces=[]
    for face in s[2]:
        p=xyz[list(face)]
        if not np.allclose(np.linalg.norm(p,axis=1),radius,rtol=1e-12,atol=0):continue
        U=p[1:]-p[0];normal=np.cross(U[0],U[1]);area=np.linalg.norm(normal)/2
        if area<=0:raise ValueError('degenerate face')
        normal/=2*area
        if normal@p.mean(axis=0)<0:normal=-normal
        e=U[0]/np.linalg.norm(U[0]);frame=np.stack((e,np.cross(normal,e)))
        # Tangential barycentric gradients. Mean Whitney edge form on
        # this triangle is (grad lambda_j-grad lambda_i)/3.
        g=np.linalg.solve(U@U.T,U);g=np.vstack((-g.sum(axis=0),g))
        L=np.zeros((2,N));full=np.zeros((3,2,N))
        for i,j in ((0,1),(0,2),(1,2)):
            k=m[1][(face[i],face[j])]
            L[:,k]=frame@(g[j]-g[i])/(3*np.sqrt(me[k]))
            for v in range(3):
                full[v,:,k]=frame@((v==i)*g[j]-(v==j)*g[i])/np.sqrt(me[k])
        assert np.allclose(full.mean(axis=0),L)
        # Degree-two triangle integration: mean-square minus square-mean.
        variation=(full-L[None,:,:])/np.sqrt(12)
        out.append(L);faces.append(dict(id=tuple(face),area=float(area),normal=normal,frame=frame,variation=variation))
    if not out:raise ValueError('missing boundary')
    return np.vstack(out),faces

def tube_state(segments,mu,upper_ref,lower_ref):
    """Real energy-normalized thin-tube mass/spring coordinates.
    Same tension, mass and flux as frequency-domain tube donor.
    Two reference wave ports at endpoints, force/velocity convention.
    """
    if not segments or min(mu,upper_ref,lower_ref)<=0:raise ValueError('tube domain')
    n=len(segments);D=np.zeros((n+1,n));m=np.zeros(n+1);drag=m.copy();k=[];dash=[];flux=None
    for j,s in enumerate(segments):
        l,A,B,rho,d,g=finite([s['length'],s['area'],s['B'],s['rho'],s.get('dashpot',0),s.get('drag_per_m',0)])
        if min(l,A,B,rho)<=0 or min(d,g)<0:raise ValueError('segment domain')
        if flux is None:flux=A*B
        if not np.isclose(A*B,flux,rtol=1e-12,atol=0):raise ValueError('magnetic flux')
        D[j,j]=-1;D[j+1,j]=1;k.append(B*B*A/(mu*l));dash.append(d)
        m[j:j+2]+=rho*A*l/2;drag[j:j+2]+=g*l/2
    a=np.sqrt(k)[:,None]*D.T/np.sqrt(m)[None,:]
    J=np.block([[np.zeros((n,n)),a],[-a.T,np.zeros((n+1,n+1))]])
    R=np.zeros_like(J);R[n:,n:]=(D@np.diag(dash)@D.T+np.diag(drag))/np.sqrt(m[:,None]*m[None,:])
    C=np.zeros((len(J),2));C[n,0]=np.sqrt(upper_ref/m[0]);C[-1,1]=np.sqrt(lower_ref/m[-1])
    return J,R,C

def midpoint(x,J,R,C,a,dt):
    """Power-normalized wave boundary. Exact algebraic midpoint identity,
    floating solve checked by independent energy ledger.
    """
    x,a=finite(x),finite(a);J,R,C=map(finite,(J,R,C));n=len(x)
    if J.shape!=(n,n) or R.shape!=J.shape or C.shape!=(n,len(a)) or dt<=0 or not np.isfinite(dt):
        raise ValueError('state chart')
    if not np.allclose(J,-J.T,rtol=1e-12,atol=1e-12) or not np.allclose(R,R.T,rtol=1e-12,atol=1e-12):
        raise ValueError('power generator')
    if np.linalg.eigvalsh(R)[0]<-1e-11*max(np.linalg.norm(R,2),1e-30):
        raise ValueError('nonpassive loss')
    A=J-R-C@C.T;I=np.eye(n)
    y=solve(I-dt*A/2,(I+dt*A/2)@x+2*dt*C@a)
    mid=(x+y)/2;b=C.T@mid-a
    loss=dt*mid@R@mid;delta=(y@y-x@x)/2
    defect=delta+loss+dt*(b@b-a@a)
    scale=max(x@x,y@y,dt*(a@a+b@b),abs(loss),1e-30)
    if abs(defect)>1e-8*scale:raise ValueError('midpoint ledger')
    return y,mid,b,float(loss)

class Planet:
    def __init__(self,radii,level,material,tubes,ya,ground_y,dt,delay_steps,collision_law):
        """Each original tetra owns a material cell. Each exterior face has
        two tangent ports, one tube per polarization. Tube endpoint reference
        must be supplied in the same local E/velocity power chart.
        Delay duration is integer*dt, a declared interface flight time, not
        inferred from solar distance. No global causal-cone claim.
        """
        self.radii=tuple(radii);self.level=level;self.dt=float(dt);self.ya=float(ya);self.gy=float(ground_y)
        if min(self.dt,self.ya,self.gy)<=0 or not np.isfinite([self.dt,self.ya,self.gy]).all() or type(delay_steps)!=int or delay_steps<1:
            raise ValueError('boundary domain')
        self.vol,self.mesh,self.ne,self.nf=geometry(self.radii,level);self.n=len(self.vol)
        self.mat=material;self.collision_law=collision_law
        self.pop=finite(material['population']);self.pool=finite(material['neutral']);self.heat=finite(material['heat_J'])
        self.chem=finite(material['formation_J_per_particle']);self.cap=finite(material['heat_capacity_J_K'])
        self.base=finite(material['base_T_K']);self.B=finite(material['B_T'])
        self.birth=finite(material['birth_velocity_m_s'])
        if self.pop.shape!=(self.n,3) or self.pool.shape!=(self.n,2) or self.heat.shape!=(self.n,) or self.chem.shape!=(3,) or self.cap.shape!=self.heat.shape or self.base.shape!=self.heat.shape or self.B.shape!=(self.n,3) or self.birth.shape!=(self.n,3,3):
            raise ValueError('material shapes')
        if min(self.pop.min(),self.pool.min(),self.heat.min(),self.chem.min())<0 or min(self.cap.min(),self.base.min())<=0 or not np.allclose(self.pop[:,0],self.pop[:,1:].sum(axis=1),rtol=1e-12,atol=0):
            raise ValueError('material domain')
        self.model=self.build()
        L,faces=boundary_trace(self.radii,level,self.model,True)
        G,inner=boundary_trace(self.radii,level,self.model,False)
        self.C=L.T*np.sqrt(np.repeat([f['area']*self.ya for f in faces],2))[None,:]
        # Ground mean trace plus exact quadratic face-variation form for
        # this piecewise affine boundary approximation; all ground work loss.
        G=G*np.sqrt(np.repeat([f['area']*self.gy for f in inner],2))[:,None]
        self.ground=G.T@G
        for f in inner:
            V=f['variation'].reshape(-1,G.shape[1]);self.ground+=self.gy*f['area']*(V.T@V)
        self.faces=faces
        if len(tubes)!=self.C.shape[1]:raise ValueError('one tube per tangent coordinate')
        self.tubes=[]
        for spec in tubes:
            j=int(spec['face'])
            if not 0<=j<len(faces) or j!=len(self.tubes)//2:raise ValueError('face order')
            seg=spec['segments'];end=seg[-1]
            if not np.isclose(end['area'],faces[j]['area'],rtol=1e-12,atol=0):
                raise ValueError('tube/face area correspondence')
            ref=end['area']*end['B']**2*self.ya
            self.tubes.append(tube_state(seg,spec['mu'],spec['upper_ref'],ref))
        self.x=np.zeros(self.C.shape[0]);self.z=[np.zeros(len(t[0])) for t in self.tubes]
        self.down=np.zeros((delay_steps,len(tubes)));self.up=self.down.copy()
    def build(self):
        mag=np.linalg.norm(self.B,axis=1);axis=np.divide(self.B,mag[:,None],out=np.tile([0.,0.,1.],(self.n,1)),where=mag[:,None]>0)
        nu=finite(self.collision_law(self.base+self.heat/self.cap,self.pop))
        if nu.shape!=self.pop.shape or np.any(nu<0):raise ValueError('collision law')
        return construct(self.radii,self.level,np.arange(self.n),self.vol,self.pop*CHARGE**2/MASS,nu,mag[:,None]*CHARGE/MASS,axis)
    def state(self):
        return [self.x.copy(),*map(np.copy,self.z),self.down.copy(),self.up.copy(),self.pop.copy(),self.pool.copy(),self.heat.copy()]
    def energy(self):
        return (self.x@self.x+sum(z@z for z in self.z))/2+self.dt*(np.sum(self.down**2)+np.sum(self.up**2))+self.heat.sum()+np.einsum('is,i,s->',self.pop,self.vol,self.chem)
    def step(self,outer,deposition,cooling,eta=1.):
        """Advance entire finite system. External deposit in J, not antenna
        watts. Source waves, field memory, transit queues and populations
        retained. Refuse unpaid birth/thermal events transactionally.
        """
        outer,deposition,cooling=map(finite,(outer,deposition,cooling))
        if outer.shape!=(len(self.tubes),) or deposition.shape!=(self.n,) or cooling.shape!=deposition.shape or min(deposition.min(),cooling.min())<0 or not 0<eta<=1:
            raise ValueError('input domain')
        before=self.energy();dt=self.dt
        z=[];down=[];out=[];tube_loss=0.
        for i,(J,R,C) in enumerate(self.tubes):
            y,_,b,w=midpoint(self.z[i],J,R,C,[outer[i],self.up[0,i]],dt)
            z.append(y);out.append(b[0]);down.append(b[1]);tube_loss+=w
        model=self.build();R=model['loss'];J=model['exchange']
        x,mid,up,loss=midpoint(self.x,J,R+self.ground,self.C,self.down[0],dt)
        ground=float(dt*mid@self.ground@mid)
        local=(dt*np.diag(R)*mid**2)[self.ne+self.nf:].reshape(self.n,9).sum(axis=1)
        if abs(loss-ground-local.sum())>1e-8*max(abs(loss),ground,local.sum(),1e-30):raise ValueError('collision partition')
        pop=self.pop.copy();pool=self.pool.copy();heat=self.heat.copy()
        for i in range(self.n):
            r,b,pool[i]=reaction(pop[i],pool[i],self.base[i]+heat[i]/self.cap[i],(local[i]+deposition[i])/dt,dt,self.mat['kinetics'])
            sl=slice(self.ne+self.nf+9*i,self.ne+self.nf+9*i+9)
            x[sl],new,w=event(x[sl],pop[i],r,b,self.birth[i],self.vol[i])
            chem=self.vol[i]*((new-pop[i])@self.chem)
            heat[i]+=local[i]+deposition[i]-cooling[i]-chem-w[0]+w[1]+w[2];pop[i]=new
            if heat[i]<0:raise ValueError('unpaid selected material event')
        # Actual in-flight samples retain memory; arrival cannot precede launch.
        D=np.vstack((self.down[1:],down));U=np.vstack((self.up[1:],up))
        after=(x@x+sum(y@y for y in z))/2+dt*(np.sum(D**2)+np.sum(U**2))+heat.sum()+np.einsum('is,i,s->',pop,self.vol,self.chem)
        incoming=dt*(outer@outer);outgoing=dt*np.dot(out,out);paid=float(deposition.sum()/eta);driver_loss=paid-deposition.sum()
        defect=after-before-incoming-paid+outgoing+tube_loss+ground+cooling.sum()+driver_loss
        if abs(defect)>1e-8*max(abs(after),abs(before),incoming,paid,1e-30):raise ValueError('complete energy ledger')
        self.x,self.z,self.down,self.up,self.pop,self.pool,self.heat=x,z,D,U,pop,pool,heat
        return dict(incident_J=float(incoming),outgoing_J=float(outgoing),tube_loss_J=tube_loss,
                    ground_loss_J=ground,collision_internal_J=float(local.sum()),controller_input_J=paid,
                    driver_loss_J=float(driver_loss),cooling_J=float(cooling.sum()),storage_delta_J=float(after-before),
                    defect_J=float(defect),physical_admission=False)
    def run(self,steps,rtol=1e-9,atol=0.):
        initial=self.state();rows=[self.step(**s) for s in steps];end=self.state()
        residual=[float(np.linalg.norm(a-b)) for a,b in zip(initial,end)]
        return dict(rows=rows,endpoint_residual=residual,
                    restored=all(np.allclose(a,b,rtol=rtol,atol=atol) for a,b in zip(initial,end)),
                    storage_delta_J=sum(r['storage_delta_J'] for r in rows),
                    physical_admission=False,continuum_cone_admitted=False)

def fixture():
    radii=(1.,1.2);v,mesh,ne,nf=geometry(radii,0);n=len(v)
    # Synthetic zero-population chart, then nonzero population with frozen
    # chemistry. Boundary geometry comes from actual tetrahedral mesh.
    def make(density):
        material=dict(population=np.tile([2*density,density,density],(n,1)),neutral=np.ones((n,2)),
                      heat_J=np.zeros(n),formation_J_per_particle=[0.,1.,1.],heat_capacity_J_K=np.ones(n),
                      base_T_K=np.ones(n),B_T=np.zeros((n,3)),birth_velocity_m_s=np.zeros((n,3,3)),
                      kinetics=dict(recombination_m3_s=[0.,0.],ionization_s_inv=[0.,0.],heater_ionization_per_J=[0.,0.]))
        model=construct(radii,0,np.arange(n),v,np.zeros((n,3)),np.ones((n,3)),np.zeros((n,3)),np.tile([0.,0.,1.],(n,1)))
        L,faces=boundary_trace(radii,0,model)
        tubes=[dict(face=j,mu=1.,upper_ref=f['area'],segments=[dict(length=1.,area=f['area'],B=1.,rho=1.)]) for j,f in enumerate(faces) for _ in range(2)]
        return Planet(radii,0,material,tubes,1.,1.,.01,2,lambda T,p:np.ones_like(p))
    p=make(0.);z=np.zeros(len(p.tubes));s=dict(outer=z,deposition=np.zeros(n),cooling=np.zeros(n))
    assert p.run([s])['restored']
    p=make(1.);a=z.copy();a[0]=1.
    p.step(**dict(s,outer=a));assert np.linalg.norm(p.x)==0
    p.step(**s);assert np.linalg.norm(p.x)==0
    p.step(**s);assert np.linalg.norm(p.x)>0
    assert p.energy()>0
    print('PASS actual Whitney boundary, delayed wave coupling and full finite energy/return controls',flush=True)
if __name__=='__main__':fixture()
