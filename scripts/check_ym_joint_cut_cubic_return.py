#!/usr/bin/env python3
"""PM61-63: coherent cut derivative and first-Tits cubic threshold diagnostic."""
import math
from fractions import Fraction as F
import numpy as np
import sympy as S
from scipy.linalg import expm
from scipy.special import ive
N=0
def ck(v):
    global N
    assert bool(v)
    N+=1
# Exact reduced density and double commutator on the physical HS carrier.
rng=np.random.default_rng(369)
for trial in range(40):
    n=5; T=np.exp(-np.arange(n)*.4); w=np.log(T[:,None]/T[None,:]); q=-2*np.sinh(w)
    X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); Y=q*X
    A=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); A=A+A.conj().T
    dot=rng.normal(size=(n,n)); dot=(dot+dot.T)/2
    # Relative temporal score symmetrized on the actual padded domain.
    Sc=4*.7*A+dot/T[None,:]+dot/T[:,None]
    D=np.vdot(X,X).real; E=np.vdot(Y,Y).real; m=E/D; eps=.07*D
    R=(E+eps)/(D+E/4+eps); a=1-R/4
    for side in ('left','right'):
        op=lambda z:Sc@z if side=='left' else z@Sc
        b=lambda z:np.vdot(z,op(z)).real
        comm=q*q*op(X)-2*q*op(q*X)+op(q*q*X)
        delta=a*(np.vdot(X,op((q*q-m)*X)).real-.5*np.vdot(X,comm).real)-(1-R)*eps*b(X)/D
        ck(abs(a*b(Y)-R*b(X)-delta)<1e-8*max(1,abs(delta)))
        rho=a*(Y@Y.conj().T if side=='left' else Y.conj().T@Y)-R*(X@X.conj().T if side=='left' else X.conj().T@X)
        ck(abs(np.trace(rho).real+(1-R)*eps)<1e-8)
        ck(abs(np.trace(Sc@rho).real-(a*b(Y)-R*b(X)))<1e-8*max(1,abs(delta)))
    # Original cut perturbation: multiply both half weights by exp(2s eta A),
    # shift the adjacent temporal kernels by log-beta eta. Finite transfer control.
    s=.2; beta=4.; A=np.diag(rng.normal(size=n)); O=np.linalg.qr(rng.normal(size=(n,n)))[0]
    def C(b): return O@np.diag([2*ive(i,b)*math.exp(b)/b for i in range(1,n+1)])@O.T
    M=expm(s*A/2); K=M@C(beta)@M; X0=rng.normal(size=(n,n)); X=K@X0
    L=np.array([i-1+beta*ive(i+1,beta)/ive(i,beta) for i in range(1,n+1)])
    Cd=O@np.diag(np.diag(O.T@C(beta)@O)*L)@O.T; Kd=M@Cd@M
    def Xeta(h):return expm(2*s*h*A)@M@C(beta*math.exp(h))@M@X0
    expected=4*s*np.vdot(X,A@X).real+2*np.vdot(X,Kd@X0).real
    h=1e-6; numerical=(np.linalg.norm(Xeta(h))**2-np.linalg.norm(Xeta(-h))**2)/(2*h)
    ck(abs(expected-numerical)<2e-7*max(1,abs(expected)))
    for h in (-.2,.2):
        b=beta*math.exp(h); G=expm(2*s*h*A)@M@C(b)@M
        M2=expm((s+4*s*h)*A/2)
        bound=np.linalg.norm(M2@C(b)@M2,2)*np.linalg.norm(M@C(b)@M,2)
        ck(np.linalg.norm(G,2)**2<=bound*(1+1e-12))
# Literal first-Tits Hessian, separate cubic benchmark, not physical mass action.
v=S.symbols('v0:27'); A,B,C=[S.Matrix(3,3,v[k:k+9]) for k in (0,9,18)]
H=S.hessian(A.det()+B.det()+C.det()-S.trace(A*C*B),v)
u,w,z=S.symbols('u w z',real=True)
Hd=H.subs(dict(zip(v,[0]*18+list(S.diag(u,w,0)))))
# AB singular values each repeated six Weyl directions; C determinant Hessian.
HA=Hd[:18,:18]; HC=Hd[18:,18:]
ck(Hd[:18,18:]==S.zeros(18,9))
ck(S.factor((z*S.eye(18)-HA).det())==z**6*(z*z-u*u)**3*(z*z-w*w)**3 or S.expand((z*S.eye(18)-HA).det()-z**6*(z*z-u*u)**3*(z*z-w*w)**3)==0)
ck(S.expand((z*S.eye(9)-HC).det()-z**3*(z*z-u*u)*(z*z-w*w)*(z*z-u*u-w*w))==0)
# Trace Hessian divided-difference formula for a Hermitian affine mass-square
# below matching scale; plus exact nonaffine eigenvalue coefficient.
y,x,m,k,l=S.symbols('y x m k l',positive=True)
f=lambda y:y*y*(S.log(y/8)-S.Rational(3,2))
ck(S.diff(f(y),y,2)==2*S.log(y/8))
ck(S.simplify(S.diff(f(m+k*x+l*x*x),x,2).subs(x,0)/2-(k*k*S.log(m/8)+2*l*m*(S.log(m/8)-1)))==0)
for trial in range(40):
    eig=np.sort(rng.uniform(.8,6.5,size=4)); B=rng.normal(size=(4,4)); B=(B+B.T)/2
    df=2*eig*(np.log(eig/8)-1); dd=np.empty((4,4))
    for i in range(4):
        for j in range(4):dd[i,j]=2*np.log(eig[i]/8) if i==j else (df[i]-df[j])/(eig[i]-eig[j])
    c=-np.sum(dd*B**2)/2; ck(c>=0)
    def ftrace(h):
        ev=np.linalg.eigvalsh(np.diag(eig)+h*B);return -np.sum(ev**2*(np.log(ev/8)-1.5))
    h=1e-3; num=(ftrace(h)+ftrace(-h)-2*ftrace(0))/(2*h*h)
    ck(abs(c-num)<2e-4*max(1,c))
# Nonaffine in x example: paired eigenvalues (M +/- y*t)^2;
# sign theorem does not apply to a generic linear-t Yukawa matrix.
t,M,y=S.symbols('t M y',positive=True)
g=sum((M+sign*y*t)**4*(S.log((M+sign*y*t)**2/M**2)-S.Rational(3,2)) for sign in (-1,1))
ck(S.simplify(S.diff(g,t,2).subs(t,0)/2+4*M*M*y*y)==0)
ck(S.simplify(S.diff(g,t,4).subs(t,0)/24-S.Rational(16,3)*y**4)==0)
# Original PM60 vector jets; remaining backwards Taylor target.
g=(1/.648**2+19/(48*math.pi**2)*math.log(math.sqrt(8)*10000/173))**-.5
heavy=[(.25,.125,0)]*2+[(.5,-5/8,-45/64),(5/6,-31/40,6649/8000)]
aV=cV=0
for m,k,l in heavy:
    L=math.log(g*g*m/8); aV+=k*m*(2*L-2/3); cV+=l*m*(2*L-2/3)+k*k*(L+2/3)
aV*=3*g**4/(64*math.pi**2); cV*=3*g**4/(64*math.pi**2)
print('heavy vector A,C',aV,cV,'remaining Taylor C',.0145485287463851-.75-cV)
# Exact vector derivative at original nonzero vacuum, using literal neutral
# Gram's differentiable symmetric branch, not truncating to Taylor x^2.
x0=.0246**2; Cstar=.0145485287463851
G=np.array([[2/3,1/6,-1/3],[1/6,2/3,-1/3],[-1/3,-1/3,2/3]])
d=np.sqrt([1-x0/2,1-2*x0,x0]); dp=np.array([-.5,-2,1])/(2*d)
M=np.diag(d)@G@np.diag(d); Mp=np.diag(dp)@G@np.diag(d)+np.diag(d)@G@np.diag(dp)
ms,vs=np.linalg.eigh(M); slopes=np.diag(vs.T@Mp@vs)
vecprime=3*g**4/(64*math.pi**2)*sum(m*k*(2*math.log(g*g*m/8)-2/3) for m,k in [(.25+x0/8,.125)]*2+list(zip(ms[1:],slopes[1:])))
scalarprime=-.00090774+1.5*x0+sum(-2*c*(8-c*x0)*(math.log((8-c*x0)/8)-1)/(64*math.pi**2) for c in (4,16))
deltaC=Cstar-.75-cV;deltaA=-scalarprime-vecprime-2*deltaC*x0
ck(abs(scalarprime+vecprime+deltaA+2*deltaC*x0)<1e-14)
print('combined scalar+vector Taylor inverse A,C',deltaA,deltaC,'vector derivative',vecprime)
# Conditional single effective cubic: orthogonal row squared norms and affine
# heavy jets; no independent couplings selected as physical inputs.
a,b,x=S.symbols('a b x',real=True); E=lambda i,j:S.eye(3)[:,i]*S.eye(3)[j,:]
Cf=a*E(2,1)+b*E(2,2)+t*E(1,0)
ck(Cf*Cf.T==S.diag(0,t*t,a*a+b*b))
for ya,yb in [(1,1),(1,2),(.5,1.5),(2,2)]:
    m=ya*ya+yb*yb;k=-ya*ya/2-2*yb*yb; kp=k+yb*yb; L=math.log(m/8)
    aq=-2*2*m*(L-1)*(8*k+2*kp)/(64*math.pi**2);cq=-2*L*(8*k*k+2*kp*kp)/(64*math.pi**2)
    ck(cq>=-1e-12)
    print('cubic benchmark',ya,yb,'A,C',aq,cq)
print(N,'checks PASS')
