"""Exact source-vertex Cartan transport on an oriented tetrahedron.
Arbitrary invertible edge transports; no flat-connection assumption.
"""
from itertools import combinations
from random import Random
import sympy as s

EDGES=list(combinations(range(4),2))
FACES=list(combinations(range(4),3))


def fields(e,G,u):
    A={(i,j):(u[i]*e[i,j])[0] for i,j in EDGES}
    T={(i,j,k):e[i,j]+G[i,j]*e[j,k]-e[i,k] for i,j,k in FACES}
    F={(i,j,k):A[i,j]+A[j,k]-A[i,k] for i,j,k in FACES}
    P={(i,j,k):(u[i]*T[i,j,k])[0] for i,j,k in FACES}
    Q={(i,j,k):((u[j]-u[i]*G[i,j])*e[j,k])[0] for i,j,k in FACES}
    return A,T,F,P,Q


def coboundary(f):
    return f[1,2,3]-f[0,2,3]+f[0,1,3]-f[0,1,2]


def main():
    rng=Random(369); counts=0; curved=0; projection_failure=0
    for _ in range(64):
        # Rational metric-preserving transports (signature -+++), with
        # noncommuting boosts and signed spatial permutations available.
        def transport():
            M=s.eye(4); j=rng.randrange(1,4); r=s.Rational(rng.choice([-2,-1,1,2]),3)
            M[0,0]=M[j,j]=(1+r*r)/(1-r*r); M[0,j]=M[j,0]=2*r/(1-r*r)
            return M
        G={ij:transport() for ij in EDGES}
        e={ij:s.Matrix([rng.randrange(-3,4) for _ in range(4)]) for ij in EDGES}
        u={i:s.Matrix([[-1,0,0,0]])*transport() for i in range(4)}
        A,T,F,P,Q=fields(e,G,u)
        for face in FACES:
            i,j,k=face
            assert F[face]==P[face]+Q[face]
            # Lorentz dual normalized to u(j)=1. Store the omitted fibre.
            v=-s.diag(-1,1,1,1)*u[i].T
            residual=T[face]-v*P[face]
            assert (u[i]*v)[0]==1 and (u[i]*residual)[0]==0
            assert v*P[face]+residual==T[face]
        assert coboundary(F)==0 and coboundary(P)==-coboundary(Q)
        DT=G[0,1]*T[1,2,3]-T[0,2,3]+T[0,1,3]-T[0,1,2]
        curvature=G[0,1]*G[1,2]-G[0,2]
        assert DT==curvature*e[2,3]
        curved+=int(curvature!=s.zeros(4))
        projection_failure+=int(coboundary(P)!=0)
        # Independent local frame changes at all vertices.
        M={i:transport() for i in range(4)}
        ep={(i,j):M[i]*e[i,j] for i,j in EDGES}
        Gp={(i,j):M[i]*G[i,j]*M[j].inv() for i,j in EDGES}
        up={i:u[i]*M[i].inv() for i in range(4)}
        Ap,Tp,Fp,Pp,Qp=fields(ep,Gp,up)
        assert (Ap,Fp,Pp,Qp)==(A,F,P,Q)
        assert all(Tp[ijk]==M[ijk[0]]*T[ijk] for ijk in FACES)
        counts+=1
    assert curved>0 and projection_failure>0
    print(f'PASS {counts} exact tetrahedral groups; curved={curved}; projected-closure failures={projection_failure}')

if __name__=='__main__': main()
