"""Exact fourth-jet relaxation controls: Gaussian polynomial and compact SU2 graph.
Not a continuous Wilson integral or a physical-depth bound.
"""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as F
import random
import sympy as s


def gaussian_controls():
    q=s.symbols('q0:2'); v=s.symbols('v0:2'); x=q+v; n=0
    for seed in range(6):
        r=random.Random(369+seed)
        H=s.Matrix([[3+seed,1],[1,2+seed]]); G=H.inv()
        @lru_cache(None)
        def wick(i,j):
            if i<0 or j<0:return 0
            if i+j==0:return 1
            if i+j==1:return 0
            if i:return (i-1)*G[0,0]*wick(i-2,j)+j*G[0,1]*wick(i-1,j-1)
            return (j-1)*G[1,1]*wick(0,j-2)
        def E(p):
            return s.expand(sum(c*q[0]**a*q[1]**b*wick(i,j) for (a,b,i,j),c in s.Poly(p,*x).terms()))
        def poly(d):
            return s.expand(sum(r.randint(-3,3)*s.prod(x[i] for i in I) for I in combinations_with_replacement(range(4),d)))
        P3,P4=poly(3),poly(4)
        # Linear and quadratic log-Jacobian terms are included in this model.
        J1,J2=poly(1),poly(2); A=P3+J1; B=P4+J2
        actual=s.expand(E(B)-(E(A*A)-E(A)**2)/2)
        c=s.Matrix([s.diff(P3,z).subs(dict.fromkeys(v,0)) for z in v]); predicted=s.expand(P4.subs(dict.fromkeys(v,0))-(c.T*G*c)[0]/2)
        for a in range(5):
            mon=q[0]**a*q[1]**(4-a);assert s.Poly(actual,*q).coeff_monomial(mon)==s.Poly(predicted,*q).coeff_monomial(mon);n+=1
        # Polarized fourth derivative: all three pairings, repeated labels included.
        C=lambda i,j:s.Matrix([s.diff(P3,vv,q[i],q[j]).subs(dict.fromkeys(x,0)) for vv in v])
        for i,j,k,l in combinations_with_replacement(range(2),4):
            direct=s.diff(P4,q[i],q[j],q[k],q[l]).subs(dict.fromkeys(x,0))
            pair=sum((C(a,b).T*G*C(c,d))[0] for a,b,c,d in [(i,j,k,l),(i,k,j,l),(i,l,j,k)])
            assert s.diff(actual,q[i],q[j],q[k],q[l]).subs(dict.fromkeys(q,0))==direct-pair;n+=1
        assert s.diff(E(A),q[0],q[0],q[1])==s.diff(P3,q[0],q[0],q[1]);n+=1
        # Centered score: linear/quadratic Gaussian covariance, mixed orientations.
        R=[s.diff(P3,q[i])+s.diff(J1,q[i]) for i in range(2)]
        for i,j in combinations_with_replacement(range(2),2):
            b=[s.Matrix([s.diff(R[k],vv).subs(dict.fromkeys(v,0)) for vv in v]) for k in (i,j)]
            M=[s.hessian(R[k],v) for k in (i,j)]
            assert s.expand(E(R[i]*R[j])-E(R[i])*E(R[j])-(b[0].T*G*b[1])[0]-s.trace(M[0]*G*M[1]*G)/2)==0;n+=1
            # Full second-order Hessian: moving conditional mean + direct + covariance.
            L=s.Matrix([s.diff(A,q[i],q[j],vv) for vv in v]); h=G*L
            drift=sum(h[k]*E(s.diff(A,v[k])) for k in range(2))
            cov=E(R[i]*R[j])-E(R[i])*E(R[j])
            full=E(s.diff(B,q[i],q[j]))-drift-cov
            assert s.expand(s.diff(actual,q[i],q[j])-full)==0;n+=1
    return n


def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def neg(a):return tuple(-x for x in a)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def qm(a,b):
    u,v=a[1:],b[1:]; return (a[0]*b[0]-dot(u,v),*add(add(tuple(a[0]*x for x in v),tuple(b[0]*x for x in u)),cross(u,v)))
Z=(F(0),)*4; I=(F(1),F(0),F(0),F(0)); z3=(F(0),)*3

def pm(a,b):
    out=[Z]*5
    for i in range(5):
        for j in range(5-i):out[i+j]=add(out[i+j],qm(a[i],b[j]))
    return out

def expjet(y,z):
    yy=dot(y,y);yz=dot(y,z);zz=dot(z,z)
    return [I,(0,*y),(-yy/2,*z),(-yz,*tuple(-yy*x/6 for x in y)),(-zz/2+yy*yy/24,*tuple(-(yy*b+2*yz*a)/6 for a,b in zip(y,z)))]

def graph(n,edges):
    B=s.zeros(len(edges),n-1)
    for e,(i,j) in enumerate(edges):
        if i:B[e,i-1]=1
        if j:B[e,j-1]=-1
    H=B.T*B; G=H.inv(); count=0; nonzero=0
    for seed in range(12):
        r=random.Random(369+seed); A=s.Matrix([[F(r.randint(-3,3),7) for _ in range(3)] for e in edges]); Y=-G*B.T*A
        a=[tuple(F(v) for v in A.row(e)) for e in range(len(edges))]; y=[z3]+[tuple(F(v) for v in Y.row(i)) for i in range(n-1)]
        c=[z3]*n
        for (i,j),w in zip(edges,a):
            c[i]=add(c[i],neg(cross(w,y[j])));c[j]=add(c[j],neg(cross(y[i],w)))
        C=s.Matrix(c[1:]);zmat=-G*C; z=[z3]+[tuple(F(v) for v in zmat.row(i)) for i in range(n-1)]
        debt=F(s.trace(C.T*G*C));assert debt>=0;count+=1;nonzero+=debt>0
        def energy(w):
            out=[F(0)]*5
            for (i,j),e in zip(edges,a):
                p=pm(pm(expjet(y[i],w[i]),expjet(e,z3)),expjet(neg(y[j]),neg(w[j])))
                for k in range(1,5):out[k]-=p[k][0]
            return out
        before=energy([z3]*n);after=energy(z)
        assert before[:4]==after[:4];count+=1
        assert after[4]==before[4]-debt/2;count+=1
        # Independent scaling probe: stationary correction minimizes the quadratic in z.
        for k in (-2,-1,0,1,2):
            test=energy([tuple(k*v for v in w) for w in z]);assert test[4]==before[4]+(F(k*k,2)-k)*debt;count+=1
    print('graph',n,len(edges),'nonzero relaxation cases',nonzero,'exact controls',count)
    return count

if __name__=='__main__':
    n=gaussian_controls();print('Gaussian polynomial exact controls',n)
    n+=graph(2,[(0,1)]*6)
    n+=graph(8,[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2])
    print('PASS',n,'exact rational/symbolic controls')
