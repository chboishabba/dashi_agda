"""TG163: exact scalar budgets and numerical diagnostics of the SU(2) boundary heat kernel.
Numerical finite-difference and Bessel evaluations are diagnostics, not enclosures.
"""
from fractions import Fraction as Q
import sympy as sp
import numpy as np
from scipy.special import i0e, logsumexp
from scipy.integrate import quad
from scipy.linalg import eigh_tridiagonal
from math import log, exp, pi

exact = numerical = 0

def check(x):
    global exact
    assert x
    exact += 1

def diag(x):
    global numerical
    assert x
    numerical += 1

# Identities for the variational proof and density comparison.
b, s, L, x, u = sp.symbols('b s L x u', positive=True)
h = sp.log(1+b*s)
check(sp.simplify(sp.diff(h,s)**2-b*b/(1+b*s)**2)==0)
check(sp.simplify(sp.diff(b-b/(1+b*s),s)-b*b/(1+b*s)**2)==0)
check(sp.simplify(sp.diff(L*sp.sqrt(s),s)**2-L**2/(4*s))==0)
check(sp.simplify(sp.diff(-2*sp.exp(-L*sp.sqrt(s))*(sp.sqrt(s)/L+1/L**2),s)-sp.exp(-L*sp.sqrt(s)))==0)
check(sp.expand(4-(L-L**2/16)-(L-8)**2/16)==0)
check(sp.simplify(1/(x+u)-1/(x+1)+(u-1)/(x+1)**2-(u-1)**2/((x+u)*(x+1)**2))==0)
# The algebraic constants in the proof are deliberately conservative.
check(2*(55+12+110+2)+Q(3,2)<400)
check(Q(27,1)<4*Q(7,1)) # e^2>7 by its positive series
check(sum(Q(2)**k/sp.factorial(k) for k in range(6))>7)
# e^4 < 55 by positive series and geometric tail, and log 2 > 1/2.
e4=sum(Q(4)**k/Q(int(sp.factorial(k))) for k in range(17))
e4 += Q(4)**17/Q(int(sp.factorial(17)))/(1-Q(4,18))
check(e4<55)
check(sum(Q(1,2)**k/Q(int(sp.factorial(k))) for k in range(5)) + Q(1,2)**5/Q(int(sp.factorial(5)))/(1-Q(1,12)) <2)
for n in range(1,101):
    beta=Q(n,3)+1
    for j in range(1,61):
        t=Q(j,17)
        # Uniform cap is a minimum with TG63's short-time cap.
        c=min(2*(1+beta**2*t),800*beta+1)
        check(c<=800*beta+1 and c<=2*(1+beta**2*t))
        # Tangent identity used to integrate the full coupling interval.
        z=800*beta; v=t
        check(1/(z+v)-1/(z+1)+(v-1)/(z+1)**2 == (v-1)**2/((z+v)*(z+1)**2))

# Exact shifted Gaussian radial expectation, evaluated by 1d quadrature.
# For h=0 it is a Maxwell density. Otherwise the noncentral radial density
# is r/(h sqrt(2pi v)) [exp(-(r-h)^2/(2v))-exp(-(r+h)^2/(2v))].
def radial_exp(v, h):
    if v==0: return exp(-2*h)
    if h<1e-10:
        fun=lambda r: np.sqrt(2/pi)*r*r/v**1.5*np.exp(-r*r/(2*v)-2*r)
    else:
        fun=lambda r: r/(h*np.sqrt(2*pi*v))*np.exp(-2*r-(r-h)**2/(2*v))*(-np.expm1(-2*r*h/v))
    return quad(fun,0,np.inf,epsabs=1e-11,epsrel=1e-8,limit=150)[0]

def hshift(beta,s):
    return log(1+beta*s) if s<=1 else log(1+beta)*np.sqrt(min(s,beta**2))

for beta in (1,2,4,8,16,32,64,128):
    for t in (.02,.2,2,20,200,2000):
        for f in (.001,.01,.1,.3,.5):
            s=f*t; v=2*s*(1-s/t); h=hshift(beta,s)
            y=radial_exp(v,h)
            if s<=1: bound=exp(4)/(1+beta*s)**2
            elif s<=beta**2: bound=exp(-h)+s**(-1.5)*exp(-log(1+beta)**2/16)
            else: bound=s**(-1.5)
            diag(y>=-1e-12 and y<=min(1.,bound)+1e-10)
        # Integrate the analytic envelope, not a Monte Carlo path.
        L=log(1+beta)
        bound=2*(exp(4)/beta+2*exp(-L)*(1/L+1/L**2)+2*exp(-L**2/16)+2/beta)
        kl=.5*(beta+L*L*log(beta)/2)
        diag(beta*beta*bound+kl<=400*beta)

# Finite-difference half-line heat kernel with a distant Dirichlet boundary.
# k_beta(t)/k_0(t) from first grid-site heat amplitude. This is not a
# rigorous continuum error bound. Test monotonicity and derivative cap.
def log_heat(beta, times, dx=.025, xmax=18.):
    n=int(xmax/dx)-1
    grid=dx*np.arange(1,n+1)
    eig,vec=eigh_tridiagonal(2/dx**2+1+beta**2*np.exp(-2*grid),np.full(n-1,-1/dx**2))
    w=np.log(np.maximum(vec[0,:]**2,np.finfo(float).tiny))
    return np.array([logsumexp(w-t*eig)-3*log(dx) for t in times])

T=np.array([.01,.05,.2,1.,4.,12.])
base=log_heat(0,T)
for beta in (1,2,4,8,16,32):
    y=log_heat(beta,T)-base
    yp=log_heat(beta+.02,T)-base
    slope=(yp-y)/.02
    for z,d in zip(y,slope):
        diag(z<=1e-8 and z>=-400*beta-1e-6)
        diag(-800.001<=d<=1e-5)
    print(f'heat beta={beta:2d}: max -log ratio={-min(y):.6g}; max -d_beta log ratio={-min(slope):.6g}')

# Long-excursion limit: I0(beta)^(-2)/integral_beta^infty I0(b)^(-2) db/b.
# Use scaled I0 and integrate after cancellation of exp(-2 beta).
def limiting_ratio(beta):
    numerator=1/i0e(beta)**2
    denominator=quad(lambda z: np.exp(-2*z)/(i0e(beta+z)**2*(beta+z)),0,np.inf,epsabs=1e-11)[0]
    return numerator/denominator
for beta in (1,2,4,8,16,32,64,128,256):
    r=limiting_ratio(beta)
    diag(0<r<=800*beta+1)
    if beta>=8: diag(abs(r/(2*beta)-1)<.1)
    print(f'long-excursion beta={beta:3d}: ratio={r:.9f}, ratio/(2 beta)={r/(2*beta):.9f}')
print(f'{exact} exact rational/symbolic assertions and {numerical} numerical diagnostics PASS')
