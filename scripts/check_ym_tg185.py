"""TG185 periodic fast determinant. Wilson DOI 10.1103/PhysRevD.10.2445,
van Baal DOI 10.1016/0370-2693(89)91467-6, lattice background hep-lat/9504006.
Exact scalar bounds + floating Hessian diagnostics, not a full field integral.
"""
import itertools as it
from fractions import Fraction as Q
import numpy as np
import sympy as sp
x=sp.Symbol('x')
c=[Q(1)]
for j in range(1,8):
    c.append(c[-1]*2*(1-Q(j*j,64))/((j+1)*(2*j+1)))
assert sp.expand((sp.chebyshevt(8,1+x/32)-1)/2-sum(v*x**(i+1) for i,v in enumerate(c)))==0
def a(i):
    if not i:return 0
    t=abs(i)-Q(1,12)
    z=Q(314,100)*t/8
    return (8*(z-z**3/6) if abs(i)<=4 else 2*t)**2
def invP(t):
    return 1/sum(c[k]*t**k for k in range(5))
box=sum(invP(a(i)+a(j)) for i,j in it.product(range(-8,9),repeat=2) if i or j)
tail=8/(c[4]*3**4*6*8**6)
assert box+tail<Q(3,4) and a(1)>5
assert 2*c[1]-6*Q(2,45)/16>Q(1,2)
print('checkpoint: rational transverse bound',float(box+tail),flush=True)

# Exact angular averages in four dimensions
S,T=sp.symbols('S T')
assert sp.expand(-S/2+S-4*(2*S+T)/24+(2*T-2*S)-sp.Rational(11,12)*(2*T-2*S))==0
for i,j in it.product(range(4),repeat=2):
    assert -int(i==j)+4*Q(int(i==j),4)==0

def curvature(L,N):
    s=lambda n:L**2*np.sin(np.arange(n)*np.pi/n)**2
    u=s(L)
    t=s(N)
    v=t[:,None,None]+u[None,:,None]+u[None,None,:]
    v[:,0,0]=1
    h=1/np.sinh(L*np.arcsinh(np.sqrt(v)/L))**2
    h[:,0,0]=0
    neg=np.empty(N)
    neg[0]=(1-L**-2)/3
    neg[1:]=1/t[1:]-1/np.sinh(L*np.arcsinh(np.sqrt(t[1:])/L))**2
    z=h.sum(axis=(1,2))-neg
    assert np.all(z<=-.25/(5+t)) and np.all(z>=-4/(1+t))
    return z.sum()*L/N
for L in (8,10,12,16,24,32,48):
    print(L,[round(curvature(L,N),8) for N in [L//2,L,2*L,4*L]])
print('checkpoint: Matsubara signs',flush=True)

I=np.eye(2,dtype=complex)
B=-1j*np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
def tr(A):return np.trace(A).real/2
def rot(v):
    t=np.linalg.norm(v)
    return I*np.cos(t)+np.sinc(t/np.pi)*np.einsum('i,ijk->jk',v,B)
def row(C,p):
    U=list(map(rot,C))
    D=np.vstack([np.eye(3)-np.exp(1j*p[i])*np.array([[-tr(b@u@a@u.conj().T) for a in B] for b in B]) for i,u in enumerate(U)])
    H=np.zeros((12,12),complex)
    for i,j in it.combinations(range(4),2):
        fs=[U[i],U[j],U[i].conj().T,U[j].conj().T]
        ph=[1,np.exp(1j*p[i]),np.exp(1j*p[j]),1]
        ix=[i,j,i,j]
        def val(replace):
            A=I
            for t,u in enumerate(fs):
                if t in replace:
                    b=B[replace[t]]
                    u=b@u if t<2 else -u@b
                A=A@u
            return tr(A)
        for t in range(4):
            k=ix[t]*3
            H[k:k+3,k:k+3]+=np.eye(3)*val({})
            for s in range(t):
                for a,b in it.product(range(3),repeat=2):
                    z=-ph[t].conjugate()*ph[s]*val({t:a,s:b})
                    y,w=k+a,ix[s]*3+b
                    H[y,w]+=z
                    H[w,y]+=z.conjugate()
    Q0=np.linalg.qr(D,mode='complete')[0][:,3:]
    M=H+D@D.conj().T
    J=D.conj().T@D
    f=lambda A:np.log(np.linalg.eigvalsh(A)).sum()
    val1=(f(Q0.conj().T@H@Q0)-f(J))/2
    val2=f(M)/2-f(J)+f(D.conj().T@np.linalg.solve(M,D))/2
    assert abs(val1-val2)<1e-10
    return val1,H,D
rng=np.random.default_rng(184)
for _ in range(32):
    p=rng.uniform(-3,3,4)
    c=rng.uniform(-.05,.05,4); c[0]=0
    val,H,D=row(np.outer(c,[0,0,1]),p)
    ref=sum(np.log(4*np.sin((p+s*c)/2).dot(np.sin((p+s*c)/2))) for s in [0,-2,2])
    assert abs(val-ref)<1e-10 and np.linalg.norm(H@D)<1e-10
    _,HH,DD=row(rng.uniform(-.03,.03,(4,3)),p)
    assert np.linalg.norm(HH@DD)>1e-9
print('checkpoint: 64 Wilson symbols and constrained determinants',flush=True)
def cross(v):
    a,b,c=v
    return np.array([[0,-c,b],[c,0,-a],[-b,a,0.]])
def continuum(C,p):
    A=np.array([2*cross(b) for b in C])
    d=np.array([1j*u*np.eye(3)+a for u,a in zip(p,A)])
    D=d.reshape(12,3)
    F=np.block([[a@b-b@a for b in A] for a in A])
    L=D.conj().T@D
    M=np.kron(np.eye(4),L)-2*F
    return M-D@D.conj().T,D
for _ in range(12):
    C=rng.normal(size=(4,3));C[0]=0
    p=rng.normal(size=4)
    C*=.05*np.linalg.norm(p)/np.linalg.norm(C)
    H,D=continuum(C,p)
    h=1e-4
    _,H1,D1=row(h*C,h*p)
    assert np.linalg.norm(H1/h**2-H)/np.linalg.norm(H)<.003
    # Sign on D is conventional; the projector is unchanged.
    assert np.linalg.norm(D1/h+D)/np.linalg.norm(D)<.003
# Fourth-order angular cubature: normalized 24-cell vertices.
def log4(M):
    Z=M(0);A=(M(1)-M(-1))/2;B0=(M(1)+M(-1))/2-Z
    assert np.linalg.norm(Z-np.eye(len(Z)))<1e-12
    return np.trace(-B0@B0/2+A@A@B0-np.linalg.matrix_power(A,4)/4).real
for _ in range(5):
    C=rng.normal(size=(4,3))/2;C[0]=0
    v=[]
    for i,j in it.combinations(range(4),2):
        for a,b in it.product([-1,1],repeat=2):
            p=np.zeros(4);p[i]=a/np.sqrt(2);p[j]=b/np.sqrt(2)
            def op(t):
                H,D=continuum(t*C,p)
                return H+D@D.conj().T,D.conj().T@D
            v.append(log4(lambda t:op(t)[0])/2-log4(lambda t:op(t)[1]))
    target=-11/3*sum(np.linalg.norm(np.cross(2*a,2*b))**2 for a,b in it.combinations(C,2))
    assert abs(np.mean(v)-target)<1e-9
print('PASS: 12 lattice principal symbols and 120 angular evaluations')
if '--plot' in __import__('sys').argv:
    import matplotlib.pyplot as plt
    from pathlib import Path
    fig,(a,b)=plt.subplots(1,2,figsize=(10,3.6),layout='constrained')
    L=16
    p=np.arange(L)*np.pi/L
    t=4*np.sin(p)**2
    u=t[:,None,None]+t[None,:,None]+t[None,None,:]
    xx=np.linspace(0,1.2,65)
    def val(y):
        return 2*sum(np.log1p((4*np.sin(v+y/(2*L))**2-t[i])/(u[:,1:,:]+t[i])).sum()+
                     np.log1p((4*np.sin(v+y/(2*L))**2-t[i])/(u[:,0,1:]+t[i])).sum()+
                     (np.log1p((4*np.sin(v+y/(2*L))**2-t[i])/(t+t[i])).sum() if i else 0)
                     for i,v in enumerate(p))
    y=np.array([val(z) for z in xx])
    a.plot(xx,y,label='Nonconstant determinant',color='#a83824')
    a.plot(xx,.5*curvature(L,L)*xx**2,ls='--',label='Quadratic term',color='#19355d')
    a.legend();a.set(xlabel='Adjoint twist (radians)',ylabel='Log determinant change',title='SU(2)  •  16⁴ periodic box')
    for r in (.5,1,2,4):
        ls=[8,12,16,24,32,48]
        b.plot(ls,[curvature(v,int(r*v)) for v in ls],'.-',label=str(r))
    b.set(xlabel='Spatial side in links',ylabel='Scaled curvature',title='Spatial zero modes excluded')
    b.legend(title='N/L',ncol=2)
    plt.rcParams['svg.hashsalt']='tg185'
    path=Path(__file__).resolve().parents[1]/'Artifacts/ym-terminal-frontier/TG185.svg'
    fig.savefig(path,metadata={'Date':None})
    path.write_text('\n'.join(l.rstrip() for l in path.read_text().splitlines())+'\n')
    fig.savefig('/tmp/tg185.png')

# Temporal sideband. Exact Taylor coefficients in external momentum
# from the continuum scalar bubble and the two spin orientations.
z,v,w=sp.symbols('z v w')
bubble=2*w**2/(1+2*v*z+z**2)
jet=sp.expand(bubble.series(z,0,3).removeO().coeff(z,2))
assert jet==8*v**2*w**2-2*w**2
assert 8*Q(1,24)-2*Q(1,4)+2==Q(11,6)
for N in (8,12,24,48):
    for k in range(1,N//2):
        y=np.cos(2*np.pi*k*np.arange(N)/N)
        assert abs(((y-np.roll(y,1))**2).sum()-2*N*np.sin(np.pi*k/N)**2)<1e-10

# Test the complete constrained continuum Schur determinant at nonzero
# sideband on a cyclic momentum grid through its exact matrix jets.
def logjet(A):
    a,b,c=A
    x=np.linalg.solve(a,b)
    return np.trace(np.linalg.solve(a,c)-x@x/2).real
def shifted(h):
    # External mode connects two slots. Derivative commutators retain
    # both signs of the external momentum.
    vals=[]
    for i,j in it.combinations(range(4),2):
        for s1,s2 in it.product([-1,1],repeat=2):
            p=np.zeros(4);p[i]=s1/np.sqrt(2);p[j]=s2/np.sqrt(2)
            # Single complex charge with antihermitian colour action i.
            d=[1j*np.diag([v,v+(h if a==0 else 0)]) for a,v in enumerate(p)]
            e=[np.zeros((2,2),complex) for a in range(4)]
            e[1]=1j*np.array([[0,1],[1,0]])
            D0=np.vstack(d);D1=np.vstack(e)
            J=[D0.conj().T@D0,D1.conj().T@D0+D0.conj().T@D1,D1.conj().T@D1]
            spin=np.block([[a@f-f@a+b@c-c@b for c,f in zip(d,e)] for a,b in zip(d,e)])
            M=[np.kron(np.eye(4),a) for a in J];M[1]-=2*spin
            V0=np.linalg.solve(M[0],D0)
            V1=np.linalg.solve(M[0],D1-M[1]@V0)
            V2=np.linalg.solve(M[0],-M[1]@V1-M[2]@V0)
            R=[D0.conj().T@V0,D1.conj().T@V0+D0.conj().T@V1,D1.conj().T@V1+D0.conj().T@V2]
            vals.append([logjet(J),logjet(M)/2-2*logjet(J),logjet(R)/2])
    return np.mean(vals,axis=0)
h=.001
ans=(shifted(h)+shifted(-h)-2*shifted(0))/(2*h*h)
# A two-slot bubble counts both orientations but uses p as origin for
# both, whereas the diagonal second slot has shifted denominator.
# Its extra tadpole has zero spherical second variation in four dimensions.
print('sideband scalar, spin, longitudinal',ans)
assert np.max(abs(ans-[1/3,-4,0]))<1e-4
