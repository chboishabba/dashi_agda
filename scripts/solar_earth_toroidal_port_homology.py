"""Exact integer surface-torus port screen; no physical source admission."""
import numpy as np


def torus_complex(m, n):
    if not isinstance(m, int) or not isinstance(n, int) or min(m,n)<3:
        raise ValueError('periodic grid needs at least 3 vertices per axis')
    N=m*n
    def v(i,j): return (i%m)*n+j%n
    def x(i,j): return v(i,j)
    def y(i,j): return N+v(i,j)
    G=np.zeros((2*N,N),dtype=np.int64)
    C=np.zeros((N,2*N),dtype=np.int64)
    for i in range(m):
        for j in range(n):
            k=v(i,j)
            G[x(i,j),k]=-1; G[x(i,j),v(i+1,j)]=1
            G[y(i,j),k]=-1; G[y(i,j),v(i,j+1)]=1
            C[k,[x(i,j),y(i+1,j),x(i,j+1),y(i,j)]]=[1,1,-1,-1]
    H=np.zeros((2*N,2),dtype=np.int64)
    H[[x(i,0) for i in range(m)],0]=1
    H[[y(0,j) for j in range(n)],1]=1
    # Cut cocycles, not metric harmonic representatives. Unit integral periods.
    D=np.zeros_like(H)
    D[[x(m-1,j) for j in range(n)],0]=1
    D[[y(i,n-1) for i in range(m)],1]=1
    return G,C,H,D


def port(G,C,H,D,s,w):
    # object integers avoid fixed-width overflow in exact incidence checks.
    G,C,H,D,s,w=map(lambda a: np.asarray(a,dtype=object),(G,C,H,D,s,w))
    if any(type(t) not in (int,np.int64,np.int32) for a in (G,C,H,D,s,w) for t in a.flat):
        raise ValueError('integer chains required')
    if G.ndim!=2 or C.ndim!=2 or C.shape[1]!=G.shape[0] or H.shape!=(G.shape[0],2) or D.shape!=H.shape or s.shape!=(C.shape[0],) or w.shape!=(2,):
        raise ValueError('common surface support')
    if np.any(C@G) or np.any(G.T@H) or np.any(C@D) or not np.array_equal(D.T@H,np.eye(2,dtype=int)):
        raise ValueError('invalid supplied cycle/cocycle witness')
    b=C.T@s+H@w
    if np.any(G.T@b) or not np.array_equal(D.T@b,w):
        raise ValueError('cycle or period mismatch')
    return b


def self_test():
    count=0
    for m,n in [(3,3),(3,6),(6,9),(9,9)]:
        G,C,H,D=torus_complex(m,n)
        for p in range(-2,3):
            for q in range(-2,3):
                s=np.arange(m*n,dtype=int)%5-2
                w=np.array([p,q]); b=port(G,C,H,D,s,w)
                assert np.array_equal(D.T@b,w)
                assert not np.any(G.T@b)
                for e in (D[:,0],D[:,1],G@np.arange(m*n)):
                    assert e@b == (e@C.T)@s+(e@H)@w
                    assert e@(3*b)==3*(b@e)
                count+=1
        # Closed non-exact drive cannot be seen by any face-boundary port.
        assert not np.any(C@D)
        assert np.array_equal(D.T@H,np.eye(2,dtype=int))
        count+=1
    print('PASS',count,'exact chain/period/power groups; abstract surface only')


if __name__=='__main__':
    self_test()
