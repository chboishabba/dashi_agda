"""Native 16-mode planetary receiving state with layer-resolved material work.

Thin sheet, stationary RMS phasor slices, explicit layer areas/volumes
and signed B vectors; no real site or antenna inferred. The original
spherical radial solver is unchanged. No physical actuator prescription.
"""
import numpy as np
from solar_earth_planetary_receiver import radial
from solar_earth_coarse_finite_access import original,herm,psd
from solar_original_thermal_replay import transfer
from solar_population_event import reaction

def material(ns,f,cells):
    """Per-cell absolute SI conductance tensor; use donor transfer at -f
    to align exp(+i omega t) native shell. Cell areas are supplied geometry,
    not inferred from quadrature or selected by power optimization.
    Each cell is a layer of a named angular column. Tangential field
    approximated constant through each thin layer; no vertical Schur lift.
    """
    Y=np.zeros((16,16),complex);parts=[];seen=set();cols={}
    rt=ns['R']+ns['ht']
    for c in cells:
        key=c['id'];col=c['column']
        if key in seen:raise ValueError('duplicate material cell')
        seen.add(key)
        area,dz=float(c['area']),float(c['thickness'])
        n=np.asarray(c['normal'],float);B=np.asarray(c['B'],float)
        pop,charge,mass,nu=map(lambda k:np.asarray(c[k],float),('density','charge','mass','collision'))
        if min(area,dz)<=0 or n.shape!=(3,) or B.shape!=(3,) or not np.isclose(n@n,1.,rtol=0,atol=1e-12):
            raise ValueError('cell geometry')
        if col in cols and (area!=cols[col][0] or not np.array_equal(n,cols[col][1])):raise ValueError('column geometry')
        cols[col]=(area,n.copy())
        if pop.ndim!=1 or not len(pop) or any(x.shape!=pop.shape for x in (charge,mass,nu)):
            raise ValueError('species chart')
        if not all(np.isfinite(x).all() for x in (n,B,pop,charge,mass,nu)) or np.any(pop<0) or np.any(mass<=0) or np.any(nu<=0):
            raise ValueError('material domain')
        if abs(pop@charge)>1e-12*max(pop@abs(charge),1e-300):raise ValueError('nonneutral cell')
        mag=np.linalg.norm(B);b=B/mag if mag else np.array([0.,0.,1.])
        J=np.cross(b,np.eye(3)).T
        sig=transfer(nu,mag*charge/mass,pop*charge**2/mass,np.tile(J,(len(pop),1,1)),-f).sum(axis=0)
        if not psd(sig):raise ValueError('nonpassive tensor')
        L=ns['angular'](n)
        atom=area*dz/(4*np.pi*rt**2*ns['ya'])*(L.T@sig@L)
        if not psd(atom):raise ValueError('nonpassive cell')
        parts.append((key,atom));Y+=atom
    if sum(a for a,_ in cols.values())>4*np.pi*rt**2*(1+1e-12):raise ValueError('surface area budget')
    # Unique column area budget only; actual patch nonoverlap, thin-layer
    # validity and accurate angular quadrature are supplied physical premises.
    return Y,parts

def forward(ns,f,T,u,cells,background=None):
    """Whole upstream + native radial + layer material, no collector.
    Background is independent passive sheet portion excluding all supplied
    cell species (do not use the old whole phenomenological sheet on top).
    Outer and internal waves in sqrt(W); top native e=r E_t coordinate.
    """
    T=np.asarray(T,complex);u=np.asarray(u,complex)
    if u.ndim==1:u=u[:,None]
    m=u.shape[0];n=16;I=np.eye(n)
    if T.shape!=(m+n,m+n) or not np.isfinite(T).all() or not np.isfinite(u).all():
        raise ValueError('source chart')
    loss=herm(np.eye(m+n)-T.conj().T@T)
    if np.linalg.eigvalsh(loss)[0]<-1e-10:raise ValueError('nonpassive upstream')
    F,H,YB,_=radial(ns,f);Y,parts=material(ns,f,cells)
    bg=np.zeros((n,n),complex) if background is None else np.asarray(background,complex)
    if bg.shape!=(n,n) or not psd(bg):raise ValueError('background chart')
    Y+=bg
    U,V,W,R=T[:m,:m],T[:m,m:],T[m:,:m],T[m:,m:]
    G=2*np.linalg.solve(I+Y+YB,I)-I
    loop=I-R@G
    if np.linalg.cond(loop)>1e12:raise ValueError('feedback conditioning')
    a=np.linalg.solve(loop,W@u);b=G@a;out=U@u+V@b
    E=a+b;top=E/np.sqrt(ns['kappa']);ground=np.linalg.solve(F,top)
    h1=H@ground;hg=-ns['yg']*ground
    def work(x,y):return float(np.vdot(x,y).real)
    x=np.vstack((u,b));up=work(x,loss@x);incoming=work(u,u);outgoing=work(out,out)
    absorbed={key:work(E,Yj@E) for key,Yj in parts}
    other=work(E,bg@E);ion=work(E,Y@E);lower=work(E,YB@E)
    soil=ns['kappa']*ns['yg']*work(ground,ground)
    rad=ns['kappa']*(work(ground,hg)-work(top,h1))
    defect=incoming-outgoing-up-ion-lower
    if max(abs(defect),abs(ion-other-sum(absorbed.values())),abs(lower-soil-rad))>1e-8*max(incoming,1e-30):
        raise ValueError('same-state work partition')
    if min([up,other,ion,lower,soil,rad]+list(absorbed.values())) < -1e-9*max(incoming,1e-30):
        raise ValueError('negative absorption')
    return dict(top_field=top,ground_field=ground,sheet=Y,internal_incident=a,
                external_incident_W=incoming,external_out_W=outgoing,upstream_loss_W=up,
                ionosphere_heat_W=ion,cell_absorbed_W=absorbed,background_absorbed_W=other,
                lower_inward_W=lower,soil_W=soil,radial_W=rad,residual_W=defect,
                physical_admission=False)

def reaction_target(cell,absorbed_J,dt,target_ions,target_heat,cooling,eta=1.,tol=1e-9):
    """Inverse of selected two-ion material transition. The target supplies
    both final ion densities and thermal J. Pay actual whole-field absorbed
    work once, calculate remaining external deposition, then reopen original
    reaction using TOTAL deposited power. No antenna-to-deposition law.
    Fixed volume, no advection, stationary field per slice.
    """
    pop=np.asarray(cell['density'],float);pool=np.asarray(cell['neutral_pool'],float)
    target=np.asarray(target_ions,float);energies=np.asarray(cell['ion_energy_J'],float)
    heat=float(cell['heat_J']);cap=float(cell['heat_capacity_J_K']);base=float(cell['base_T_K'])
    V=float(cell['area'])*float(cell['thickness'])
    if pop.shape!=(3,) or pool.shape!=(2,) or target.shape!=(2,) or energies.shape!=(2,):
        raise ValueError('two-ion chart')
    vals=np.r_[pop,pool,target,energies,heat,cap,base,V,absorbed_J,dt,target_heat,cooling,eta,tol]
    if not np.isfinite(vals).all() or min(pop.min(),pool.min(),target.min(),heat,target_heat,cooling,absorbed_J)<0 or min(energies.min(),cap,base,V,dt,tol)<=0 or not 0<eta<=1:
        raise ValueError('state domain')
    if not np.isclose(pop[0],pop[1:].sum(),rtol=tol,atol=0):raise ValueError('neutrality')
    if np.any(target>pool+pop[1:]):return dict(status='REFUSED_NEUTRAL_RESERVOIR')
    delta_chemical=V*float(energies@(target-pop[1:]))
    deposit=target_heat-heat+delta_chemical+cooling
    controller=deposit-absorbed_J
    scale=max(abs(deposit),abs(absorbed_J),abs(delta_chemical),heat,target_heat,cooling,1e-30)
    if controller < -tol*scale:return dict(status='REFUSED_SELECTED_HEAT_TARGET',required_controller_J=controller)
    controller=max(0.,controller)
    temperature=base+heat/cap
    r,b,new_pool=reaction(pop,pool,temperature,(absorbed_J+controller)/dt,dt,cell['kinetics'])
    new=pop-r+b
    if not np.allclose(new[1:],target,rtol=tol,atol=tol*max(np.max(target),np.max(pop),1e-30)):
        return dict(status='REFUSED_SELECTED_KINETIC_TARGET',actual_ions=new[1:],requested=target)
    new_heat=heat+absorbed_J+controller-V*float(energies@(new[1:]-pop[1:]))-cooling
    if abs(new_heat-target_heat)>tol*scale or new_heat < -tol*scale:
        raise ValueError('thermal replay')
    updated=dict(cell,density=new,neutral_pool=new_pool,heat_J=max(0.,new_heat))
    # Caller supplies source-backed collision law of updated state; do not
    # retain frozen nu silently when temperature/population changes.
    updated['collision']=None
    return dict(status='CONDITIONAL_REACTION_TARGET',cell=updated,controller_deposition_J=controller,
                controller_input_J=controller/eta,chemical_delta_J=delta_chemical,
                absorbed_J=absorbed_J,cooling_J=cooling,physical_admission=False)

def replay_history(ns,f,T,u,cells,steps,collision_law,background=None,eta=1.):
    """Same ordered material/field sequence, quasi-steady slice model.
    Each row's absorbed work comes only from that row's forward solution.
    No independent attribution of field storage or transient replenishment;
    no cycle-level net power assertion, even when material returns.
    """
    cells=[dict(c) for c in cells];initial=[(np.array(c['density']),np.array(c['neutral_pool']),float(c['heat_J'])) for c in cells]
    receipts=[]
    for s in steps:
        dt=float(s['dt'])
        if not np.isfinite(dt) or dt<=0:raise ValueError('duration')
        for c in cells:c['collision']=collision_law(c,c['base_T_K']+c['heat_J']/c['heat_capacity_J_K'])
        r=forward(ns,f,T,u,cells,background)
        next_cells=[];paid=0.
        for c in cells:
            key=c['id'];target=s['target'][key]
            z=reaction_target(c,dt*r['cell_absorbed_W'][key],dt,target['ions'],target['heat_J'],target['cooling_J'],eta)
            if z['status']!='CONDITIONAL_REACTION_TARGET':
                return dict(status=z['status'],cell=key,completed_steps=len(receipts),physical_admission=False)
            next_cells.append(z['cell']);paid+=z['controller_input_J']
        receipts.append(dict(outer_incident_J=dt*r['external_incident_W'],outer_out_J=dt*r['external_out_W'],
                            upstream_loss_J=dt*r['upstream_loss_W'],material_absorbed_J=dt*sum(r['cell_absorbed_W'].values()),
                            background_absorbed_J=dt*r['background_absorbed_W'],lower_inward_J=dt*r['lower_inward_W'],
                            external_controller_J=paid))
        cells=next_cells
    restored=all(np.allclose(c['density'],x,rtol=1e-9,atol=0) and np.allclose(c['neutral_pool'],y,rtol=1e-9,atol=0)
                 and np.isclose(c['heat_J'],h,rtol=1e-9,atol=0) for c,(x,y,h) in zip(cells,initial))
    return dict(status='CONDITIONAL_QUASISTEADY_MATERIAL_HISTORY',rows=receipts,
                material_restored=restored,full_dynamic_return=False,physical_admission=False)

def fixture():
    ns=original();I=np.eye(16);T=np.block([[I/3,2*I/3],[2*I/3,I/3]])
    u=np.zeros(16,complex);u[0]=1
    # Synthetic SI-scaled chart; no geographical site, no selected band.
    cell=dict(id='fixture-layer',column='fixture',area=1e6,thickness=100.,
              normal=[0.,0.,1.],B=[0.,0.,1.],density=[2.,1.,1.],
              charge=[-1.,1.,1.],mass=[1.,2.,3.],collision=[1.,1.,1.],
              neutral_pool=[2.,2.],ion_energy_J=[1.,1.],heat_J=0.,heat_capacity_J_K=1.,
              base_T_K=1.,kinetics=dict(recombination_m3_s=[0.,0.],
                 ionization_s_inv=[0.,0.],heater_ionization_per_J=[0.,0.]))
    f=.005;r=forward(ns,f,T,u,[cell]);assert abs(r['residual_W'])<1e-8
    assert abs(sum(r['cell_absorbed_W'].values())-r['ionosphere_heat_W'])<1e-8
    # All absorbed work goes into heat; no invented controller deposition.
    w=r['cell_absorbed_W'][cell['id']]
    z=reaction_target(cell,w,1.,[1.,1.],w,0.)
    assert z['status']=='CONDITIONAL_REACTION_TARGET' and z['controller_input_J']==0.
    s=replay_history(ns,f,T,u,[cell],[dict(dt=1.,target={cell['id']:dict(ions=[1.,1.],heat_J=w,cooling_J=0.)})],
                     lambda c,T:[1.,1.,1.])
    assert s['status']=='CONDITIONAL_QUASISTEADY_MATERIAL_HISTORY' and not s['full_dynamic_return']
    assert forward(ns,f,T,u*0,[cell])['ionosphere_heat_W']==0.
    print('PASS native material work partition, reaction inverse and same-field history controls',flush=True)
if __name__=='__main__':fixture()
