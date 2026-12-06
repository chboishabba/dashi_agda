"""Conditional ambient chain weld and real one-port inverse; no physical admission."""
import numpy as np


def ints(a):
    a = np.asarray(a, dtype=object)
    if any(not isinstance(x, (int, np.integer)) or isinstance(x, (bool, np.bool_)) for x in a.flat):
        raise ValueError('integer chain required')
    return np.vectorize(int, otypes=[object])(a)


def ambient_spec(G,C,g,c,H,E,F,V,T,s,w,key):
    # G,C ambient gradient/curl; g,c surface gradient/curl.
    # E,F,V embed edges, faces, vertices; T spans both surface periods.
    G,C,g,c,H,E,F,V,T,s,w=map(ints,(G,C,g,c,H,E,F,V,T,s,w))
    if any(a.ndim!=2 for a in (G,C,g,c,H,E,F,V,T)):
        raise ValueError('matrix support')
    if (C.shape[1]!=len(G) or c.shape[1]!=len(g) or
        H.shape!=(len(g),2) or E.shape!=(len(G),len(g)) or
        F.shape!=(len(C),len(c)) or V.shape!=(G.shape[1],g.shape[1]) or
        T.shape!=(len(C),2) or s.shape!=(len(c),) or w.shape!=(2,)):
        raise ValueError('common chain support')
    if (np.any(C@G) or np.any(c@g) or np.any(g.T@H) or
        not np.array_equal(G.T@E,V@g.T) or
        not np.array_equal(C.T@F,E@c.T) or not np.array_equal(C.T@T,E@H)):
        raise ValueError('missing chain map or ambient spanning witness')
    sigma=F@s+T@w; b=E@(c.T@s+H@w)
    if not np.array_equal(C.T@sigma,b) or np.any(G.T@b) or not np.any(b):
        raise ValueError('zero or inconsistent ambient port')
    # Existing ports uses floating arithmetic: bound each row's absolute sum
    # to keep all integer products and sums exactly representable in binary64.
    if max(abs(sigma),default=0)>2**53 or max(abs(C.T)@abs(sigma),default=0)>2**53:
        raise ValueError('ambient port outside exact binary64 integer support')
    return dict(id=key,family='inductive',surface=[int(x) for x in sigma]),b


def ambient_port(G,C,regions,*args):
    from solar_earth_p0_receiver_geometry import ports
    spec,b=ambient_spec(G,C,*args)
    B,ends=ports(G,C,regions,[spec])
    if not np.array_equal(B[:,0],b) or np.any(ends):
        raise ValueError('existing receiver changed winding')
    return B,ends


def reverse_one_port(A,B,F):
    # Real, fixed winding b=B x; F columns are weighted source realizations.
    # Strict Hermitian loss and independent real B required; no null damping.
    A,B,F=map(np.asarray,(A,B,F))
    if (A.ndim!=2 or A.shape[0]!=A.shape[1] or B.ndim!=2 or F.ndim!=2 or
        B.shape[0]!=len(A) or F.shape[0]!=len(A) or not B.shape[1] or
        not F.shape[1] or np.iscomplexobj(B) or
        not all(np.isfinite(a).all() for a in (A,B,F))):
        raise ValueError('common real geometry and source support')
    if np.linalg.eigvalsh((A+A.conj().T)/2).min()<=0 or np.linalg.matrix_rank(B)!=B.shape[1]:
        raise ValueError('reopen null or redundant modes')
    Z=B.T@np.linalg.solve(A,B); U=B.T@np.linalg.solve(A,F)
    R=(Z.real+Z.real.T)/2; K=(U@U.conj().T).real
    L=np.linalg.cholesky(R); Li=np.linalg.solve(L,np.eye(len(R)))
    Q=Li@K@Li.T; lam,W=np.linalg.eigh((Q+Q.T)/2)
    x=Li.T@W[:,-1]; b=B@x; z=x@Z@x; u=x@U
    y=1/z.conjugate(); v=np.linalg.solve(A+y*np.outer(b,b),F)
    work=float(y.real*np.linalg.norm(b@v)**2)
    return dict(coeff=x,port=b,impedance=z,admittance=y,work=work,
                relaxed_optimum=float(lam[-1]/4),R=R,K=K,
                physical_admission=False,rank_certified=False)


def fixture(m,n):
    # Explicit abstract cone filling both periods; not a 3D physical mesh.
    from solar_earth_toroidal_port_homology import torus_complex
    g,c,H,D=torus_complex(m,n); ne,nv=g.shape; nf=len(c)
    G=np.block([[g,np.zeros((ne,1),int)],[np.eye(nv,dtype=int),-np.ones((nv,1),int)]])
    C=np.block([[c,np.zeros((nf,nv),int)],[np.eye(ne,dtype=int),-g]])
    E=np.vstack((np.eye(ne,dtype=int),np.zeros((nv,ne),int)))
    F=np.vstack((np.eye(nf,dtype=int),np.zeros((ne,nf),int)))
    V=np.vstack((np.eye(nv,dtype=int),np.zeros((1,nv),int)))
    T=np.vstack((np.zeros((nf,2),int),H))
    return G,C,g,c,H,E,F,V,T,D


def selftest(integration=False):
    chains=negative=modal=0
    for m,n in ((3,3),(3,6),(6,9)):
        G,C,g,c,H,E,F,V,T,D=fixture(m,n)
        s=np.arange(len(c),dtype=int)%3-1
        for p in range(-2,3):
            for q in range(-2,3):
                w=[p,q]; spec,b=ambient_spec(G,C,g,c,H,E,F,V,T,s,w,'loop')
                assert np.array_equal(D.T@E.T@b,w)
                for e in (E@D[:,0],E@D[:,1],G@np.arange(G.shape[1])):
                    assert e@b==(C@e)@spec['surface']
                if integration:
                    B,ends=ambient_port(G,C,['unused']*G.shape[1],g,c,H,E,F,V,T,s,w,'loop')
                    assert np.array_equal(B[:,0],b) and not np.any(ends)
                chains+=1
        for bad in (np.zeros_like(T),-T):
            try: ambient_spec(G,C,g,c,H,E,F,V,bad,s,[1,0],'bad')
            except ValueError: negative+=1
            else: raise AssertionError('missing or reversed span admitted')
    rng=np.random.default_rng(369)
    for n in (3,6,9):
        for _ in range(12):
            X=rng.normal(size=(n,n)); H=X.T@X+np.eye(n); J=X-X.T
            P=rng.normal(size=(n,3)); a=rng.normal(size=(3,4))+1j*rng.normal(size=(3,4))
            M=np.eye(n); omega=.7; A=H-J+P@P.T+1j*omega*M; F=2*P@a
            B=rng.normal(size=(n,2)); z=reverse_one_port(A,B,F)
            assert np.isclose(z['work'],z['relaxed_optimum'])
            assert z['work']<=np.vdot(a,a).real+1e-10
            for t in np.linspace(0,2*np.pi,65):
                x=np.array([np.cos(t),np.sin(t)])
                assert x@z['K']@x/(4*(x@z['R']@x))<=z['work']+1e-10
            if integration:
                from solar_earth_p0_receiver_geometry import compare
                y=compare(M,H,J,P,z['port'][:,None],a,omega,np.array([[z['admittance']]]))
                assert np.isclose(y['load_input'],z['work']) and abs(y['residual'])<1e-9
            modal+=1
    # Real coil cannot use arbitrary complex geometry to match quadrature drive.
    z=reverse_one_port(np.eye(2),np.eye(2),np.array([[1],[1j]]))
    assert np.isclose(z['work'],.25)
    assert np.isclose(np.linalg.eigvalsh(np.array([[1,-1j],[1j,1]])).max()/4,.5)
    modal+=1
    print('PASS',chains,'ambient chains;',negative,'refusals;',modal,'inverse groups; integration=',integration)


def same_object_test(integration=False):
    # One ambient complex, actual mapped chain columns, common synthetic source.
    G,C,g,c,H,E,F,V,T,D=fixture(3,3); n=len(G)
    s=np.zeros(len(c),int); s[0]=1; zero=np.zeros_like(s)
    cols=[]; spans=[]
    for k,(sf,w) in enumerate(((s,[0,0]),(zero,[1,0]),(zero,[0,1]))):
        spec,b=ambient_spec(G,C,g,c,H,E,F,V,T,sf,w,str(k))
        if integration:
            bb,_=ambient_port(G,C,['unused']*G.shape[1],g,c,H,E,F,V,T,sf,w,str(k))
            assert np.array_equal(bb[:,0],b)
        cols.append(np.asarray(b,float)); spans.append(spec['surface'])
    B=np.column_stack(cols); S=np.column_stack(spans)
    assert np.array_equal(C.T@S,B) and not np.any(G.T@B)
    p=E@D[:,0]; P=(p/np.linalg.norm(p))[:,None]
    M=np.eye(n); loss=np.eye(n); J=np.zeros((n,n)); omega=.7
    a=np.ones((1,1),complex); A=loss-J+P@P.T+1j*omega*M; drive=2*P@a
    z=reverse_one_port(A,B,drive)
    base=reverse_one_port(A,B[:,:1],drive)
    period=reverse_one_port(A,B[:,1:2],drive)
    assert np.isclose(base['work'],0) and 0<period['work']<=z['work']+1e-10
    assert np.allclose(C.T@S@z['coeff'],z['port'])
    if integration:
        from solar_earth_p0_receiver_geometry import compare
        for r in (base,period,z):
            y=compare(M,loss,J,P,r['port'][:,None],a,omega,np.array([[r['admittance']]]))
            assert np.isclose(y['load_input'],r['work']) and abs(y['residual'])<1e-9
    print('same-object synthetic work:',base['work'],period['work'],z['work'])


if __name__=='__main__':
    import sys
    selftest('--integration' in sys.argv)
    same_object_test('--integration' in sys.argv)
