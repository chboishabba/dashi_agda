"""Conservative material transport and reaction substep on a closed graph.
Counts, momentum, thermal/chemical storage; prescribed transfers/extents only.
No calibrated rates, pressure flux, physical mesh or actuator admission.
"""
import numpy as np


def kinetic(N,P,m):
    mass=N*m[None,:]
    if np.any(P[mass==0]!=0): raise ValueError('momentum in empty species')
    return np.divide(np.sum(P*P,axis=-1),2*mass,out=np.zeros_like(mass),where=mass>0)


def step(N,P,U,m,charge,formation,elements,G,transfer,S,extent,impulse,external,stable_mix=False):
    # transfer: signed particle counts along each oriented edge and species.
    # S: species x reactions; extent: nonnegative counts per vertex/reaction.
    # impulse: reaction momentum increments per vertex/species, internal only.
    # external: independently tagged signed reaction/thermal energy per vertex.
    N,P,U,m,charge,formation,elements,G,transfer,S,extent,impulse,external=map(
        lambda a:np.asarray(a,float),(N,P,U,m,charge,formation,elements,G,transfer,S,extent,impulse,external))
    if not all(np.isfinite(x).all() for x in (N,P,U,m,charge,formation,elements,G,transfer,S,extent,impulse,external)):
        raise ValueError('nonfinite')
    v,k=N.shape
    if P.shape!=(v,k,3) or U.shape!=(v,) or any(x.shape!=(k,) for x in (m,charge,formation)) or elements.ndim!=2 or elements.shape[1]!=k or G.ndim!=2 or G.shape[1]!=v or transfer.shape!=(len(G),k) or S.ndim!=2 or S.shape[0]!=k or extent.shape!=(v,S.shape[1]) or impulse.shape!=P.shape or external.shape!=U.shape:
        raise ValueError('coordinate support')
    if np.any(N<0) or np.any(U<0) or np.any(m<=0) or np.any(extent<0): raise ValueError('positivity')
    if not np.array_equal(G,np.sign(G)) or np.any(np.sum(G==1,axis=1)!=1) or np.any(np.sum(G==-1,axis=1)!=1): raise ValueError('oriented graph')
    if not np.array_equal(elements@S,np.zeros((len(elements),S.shape[1]))) or not np.allclose(charge@S,0,rtol=0,atol=1e-12*np.max(np.abs(charge))): raise ValueError('reaction conservation')
    if not np.allclose(m@S,0,rtol=0,atol=1e-12*np.max(m)) or not np.allclose(impulse.sum(axis=1),0,rtol=0,atol=1e-12*np.max(np.abs(impulse),initial=0)):
        raise ValueError('unpaid reaction mass or momentum')
    K=kinetic(N,P,m); N1=N.copy(); P1=P.copy(); K1=K.copy(); U1=U.copy(); outgoing=np.zeros_like(N)
    # Per-particle thermal share: common temperature, equal heat capacity per particle is NOT implied.
    # This restricted closure advects a supplied lumped thermal pool pro rata by particle count.
    for e,g in enumerate(G):
        a,b=int(np.argmin(g)),int(np.argmax(g))
        for s,f in enumerate(transfer[e]):
            i,j=(a,b) if f>=0 else (b,a); f=abs(f)
            if not f: continue
            outgoing[i,s]+=f
            if outgoing[i,s]>N[i,s]: raise ValueError('outgoing donor exhausted')
            w=f/N[i,s]; p=w*P[i,s]; ke=w*K[i,s]; th=f/N[i].sum()*U[i]
            N1[i,s]-=f; N1[j,s]+=f; P1[i,s]-=p; P1[j,s]+=p
            K1[i,s]-=ke; K1[j,s]+=ke; U1[i]-=th; U1[j]+=th
    mix=K1.sum(axis=1)-kinetic(N1,P1,m).sum(axis=1)
    if stable_mix:
        # Equivalent kinetic mixing identity in the receiving mean frame.
        a0=N*m[None,:];a1=N1*m[None,:]
        v0=np.divide(P,a0[:,:,None],out=np.zeros_like(P),where=a0[:,:,None]>0)
        v1=np.divide(P1,a1[:,:,None],out=np.zeros_like(P1),where=a1[:,:,None]>0)
        mix=.5*np.sum((N-outgoing)*m[None,:]*np.sum((v0-v1)**2,axis=2),axis=1)
        for e,g in enumerate(G):
            a,b=int(np.argmin(g)),int(np.argmax(g))
            for s,f in enumerate(transfer[e]):
                i,j=(a,b) if f>=0 else (b,a)
                mix[j]+=.5*abs(f)*m[s]*np.sum((v0[i,s]-v1[j,s])**2)
    U1+=mix
    N2=N1+extent@S.T; P2=P1+impulse
    if np.any(N2<0): raise ValueError('reaction extent exhausted')
    deltaK=(kinetic(N2,P2,m)-kinetic(N1,P1,m)).sum(axis=1)
    deltaC=(N2-N1)@formation
    U2=U1+external-deltaK-deltaC
    if np.any(U2<0): raise ValueError('reaction energy unpaid')
    E0=K.sum()+U.sum()+np.sum(N@formation); E2=kinetic(N2,P2,m).sum()+U2.sum()+np.sum(N2@formation)
    dq=G.T@(transfer@charge)
    return dict(N=N2,P=P2,U=U2,edge_charge=transfer@charge,charge_change=dq,
                charge_residual=(N2-N)@charge-dq,mixing_heat=mix,
                energy_residual=E2-E0-external.sum(),physical_admission=False)



def donor_directional(F,dF,a,b,da,db):
    """Right directional derivative of signed donor flux; zero uses direction.
    a,b are per-particle payloads on the original oriented edge.
    """
    F,dF=map(float,(F,dF))
    if F>0:return dF*a+F*da
    if F<0:return dF*b+F*db
    return max(dF,0.)*a+min(dF,0.)*b


def remap_directional(N,P,m,G,F,dN,dP,dF,U=None,dU=None):
    """Actual no-reaction positive-inventory momentum remap derivative.
    Strict donor slack required; no derivative through depletion boundary.
    Includes stable mixing heat via derivative of advected kinetic energy
    minus endpoint kinetic energy (algebraically same as stable_mix).
    """
    N,P,m,G,F,dN,dP,dF=map(lambda a:np.asarray(a,float),(N,P,m,G,F,dN,dP,dF))
    nv,k=N.shape
    if P.shape!=(nv,k,3) or dP.shape!=P.shape or dN.shape!=N.shape or m.shape!=(k,) or G.ndim!=2 or G.shape[1]!=nv or F.shape!=(len(G),k) or dF.shape!=F.shape:
        raise ValueError("directional remap support")
    if not all(np.isfinite(x).all() for x in (N,P,m,G,F,dN,dP,dF)) or np.any(N<=0) or np.any(m<=0):
        raise ValueError("positive finite inventory")
    if not np.array_equal(G,np.sign(G)) or np.any((G==1).sum(1)!=1) or np.any((G==-1).sum(1)!=1):
        raise ValueError("oriented incidence")
    p=P/N[:,:,None];dp=(dP-p*dN[:,:,None])/N[:,:,None]
    K=kinetic(N,P,m);dk=np.sum(p*dp,axis=2)/m[None,:]
    k0=K/N
    N1=N+G.T@F;dN1=dN+G.T@dF
    P1=P.copy();dP1=dP.copy();K1=K.copy()
    dK1=k0*dN+N*dk
    if (U is None)!=(dU is None):raise ValueError("both thermal pool and tangent required")
    if U is not None:
        U=np.asarray(U,float);dU=np.asarray(dU,float)
        if U.shape!=(nv,) or dU.shape!=U.shape or not np.isfinite(U).all() or not np.isfinite(dU).all():
            raise ValueError("thermal tangent support")
        U1=U.copy();dU1=dU.copy()
        pay=U/N.sum(axis=1);dpay=(dU-pay*dN.sum(axis=1))/N.sum(axis=1)
    outgoing=np.zeros_like(N)
    for e,g in enumerate(G):
        a,b=int(np.argmin(g)),int(np.argmax(g))
        for j,f in enumerate(F[e]):
            donor=a if f>=0 else b
            outgoing[donor,j]+=abs(f)
            pp=f*p[donor,j];kk=f*k0[donor,j]
            dpp=donor_directional(f,dF[e,j],p[a,j],p[b,j],dp[a,j],dp[b,j])
            dkk=donor_directional(f,dF[e,j],k0[a,j],k0[b,j],dk[a,j],dk[b,j])
            P1[a,j]-=pp;P1[b,j]+=pp;dP1[a,j]-=dpp;dP1[b,j]+=dpp
            K1[a,j]-=kk;K1[b,j]+=kk;dK1[a,j]-=dkk;dK1[b,j]+=dkk
            if U is not None:
                th=f*pay[donor];dth=donor_directional(f,dF[e,j],pay[a],pay[b],dpay[a],dpay[b])
                U1[a]-=th;U1[b]+=th;dU1[a]-=dth;dU1[b]+=dth
    if np.any(outgoing>=N) or np.any(N1<=0):raise ValueError("strict donor slack required")
    v1=P1/(N1[:,:,None]*m[None,:,None])
    dkin=np.sum(v1*dP1,axis=2)-.5*m[None,:]*np.sum(v1*v1,axis=2)*dN1
    mix=(K1-kinetic(N1,P1,m)).sum(axis=1)
    dmix=(dK1-dkin).sum(axis=1)
    return dict(N=N1,P=P1,dN=dN1,dP=dP1,
                velocity=v1,dvelocity=(dP1-v1*m[None,:,None]*dN1[:,:,None])/(N1[:,:,None]*m[None,:,None]),
                mixing_heat=mix,dmixing_heat=dmix,
                **({"U":U1+mix,"dU":dU1+dmix} if U is not None else {}),
                zero_flux_count=int(np.count_nonzero(F==0)),
                physical_admission=False)


def selftest():
    rng=np.random.default_rng(369); count=0
    G=np.array([[-1,1,0],[0,-1,1],[1,0,-1]])
    m=np.array([3.,2.,1.]); charge=np.array([0.,1.,-1.]); form=np.array([0.,4.,0.]); elements=np.array([[1,1,0],[1,0,1]])
    S=np.array([[-1],[1],[1]])
    for _ in range(64):
        N=rng.uniform(10,20,(3,3)); P=N[:,:,None]*m[None,:,None]*rng.normal(size=(3,3,3)); U=np.full(3,1000.)
        F=rng.uniform(-2,2,(3,3)); extent=rng.uniform(0,1,(3,1)); impulse=rng.normal(size=P.shape); impulse-=impulse.mean(axis=1,keepdims=True); ext=rng.uniform(0,1,3)
        z=step(N,P,U,m,charge,form,elements,G,F,S,extent,impulse,ext)
        assert np.max(np.abs(z['charge_residual']))<1e-10; count+=1
        assert abs(z['energy_residual'])<1e-9; count+=1
        assert np.allclose((z['N']-N).sum(axis=0)@elements.T,0); count+=1
        assert np.allclose(z['P'].sum(axis=(0,1)),P.sum(axis=(0,1))); count+=1
        assert np.all(z['mixing_heat']>=-1e-10); count+=1
        assert np.allclose(z['N'],N+G.T@F+extent@S.T); count+=1
        try: step(N,P,U,m,charge,form,elements,G,F*100,S,extent,impulse,ext)
        except ValueError: count+=1
        else: raise AssertionError('exhaustion admitted')
    print(f'{count}/{count} conservative transport/reaction controls PASS')

if __name__=='__main__': selftest()
