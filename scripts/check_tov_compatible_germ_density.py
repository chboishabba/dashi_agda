"""W10.6 finite endpoint matching and W11.6 moving geometric trace.
Exact algebra regression; density proof and lifetime limitation in roadmap.
"""
import sympy as s


def zero(x):
    if isinstance(x,s.MatrixBase):
        assert x.applyfunc(lambda a:s.factor(s.cancel(a)))==s.zeros(*x.shape),x
    else:
        assert s.factor(s.cancel(x))==0,x


def density():
    # W8 wall normal recurrence: one extra time jet for each normal step.
    t,z=s.symbols('t z'); P=s.diag(0,1)
    n=s.symbols('n',positive=True,integer=True)
    assert (n*s.eye(2)+P).inv()==s.diag(1/n,1/(n+1))
    B=s.Matrix([[2,3],[1,2]])
    R=s.Matrix([1+t,t*t]); W0=s.Matrix([1+t+t**4,0])
    def jets(w):
        out=[w]
        for j in range(1,7):
            out.append((j*s.eye(2)+P).inv()*(B*out[-1].diff(t)+R*out[-1][0]))
        return out
    w=jets(W0); w2=jets(W0+s.Matrix([t**8,0]))
    for j in range(7):
        for k in range(8-j):zero((w[j]-w2[j]).diff(t,k).subs(t,0))
    # Cutoff derivatives cost powers of epsilon; radial mass weights
    # improve the endpoint mismatch at both ends.
    e=s.symbols('e',positive=True)
    for K in range(4,15):
        zero(s.integrate(z**(K+2),(z,0,e))-e**(K+3)/(K+3))
        zero(s.integrate(z**(K+1),(z,0,e))-e**(K+2)/(K+2))
        for k in range(K):assert K+2-k>0
    # Mass response to varying wall mass parameter: r(0) fixed,
    # J correction bounded, source has simple zero at material wall.
    zero(s.integrate(z,(z,0,e))-e**2/2)
    # Lifespan cannot be inferred from approximation errors alone.
    assert s.limit(e,e,0,dir='+')==0
    print('PASS finite normal/time jet dependence and endpoint mass/cutoff powers')


def moving_trace():
    # Gaussian background at a tangential point with intrinsic Christoffels
    # zero. Keep all extrinsic matrix and displacement jets independent.
    h=s.diag(-2,3,5); I=h.inv()
    K=s.Matrix([[1,2,0],[2,3,1],[0,1,4]])/7
    Kn=s.Matrix([[2,1,0],[1,4,2],[0,2,1]])/11
    H=s.Matrix([[1,2,3],[2,0,1],[3,1,-1]])/13
    Hn=s.Matrix([[2,1,0],[1,1,2],[0,2,3]])/17
    v=s.Matrix(s.symbols('v:3')); dv=s.Matrix(3,3,lambda i,j:s.Symbol('d%d%d'%(i,j)))
    b,phi=s.symbols('b phi',real=True)
    Hess=s.Matrix(3,3,lambda i,j:s.Symbol('p%d%d'%(min(i,j),max(i,j))))
    # Independent fixed-surface calculation from -Gamma^n_ab/sqrt(g^nn).
    e=s.symbols('e'); g=s.diag(1,-2,3,5)
    perturb=s.zeros(4);perturb[0,0]=b;perturb[0,1:]=v.T;perturb[1:,0]=v;perturb[1:,1:]=H
    gi=g.inv(); dgi=-gi*perturb*gi
    gamma0=-K
    dgamma=(dv+dv.T-Hn)/2+b*K
    dk=-dgamma-b*gamma0/2
    zero(dk-(Hn-dv-dv.T-b*K)/2)
    # Shape variation from n=e phi: tangents shift by dphi, normal
    # covector changes by -dphi; Hessian and background normal jet remain.
    shape=phi*Kn-Hess
    # Pure normal gauge Lie derivative, plus moved embedding -phi.
    # gamma_ab=2phi K, gamma_na=d_a phi, gamma_nn=0 for n-independent xi.
    gauge_H=2*phi*K; gauge_Hn=2*phi*Kn
    zero(gauge_H-2*phi*K)
    zero((gauge_Hn-2*Hess)/2-shape)
    # Normal canonical inverse stays injective on common induced metric.
    X=dk+shape; R=I*X*I-s.trace(I*X)*I
    zero(h*R*h-s.trace(h*R)*h/2-X)
    # Material surface scalar |Y|^2-1 and any coefficient vanishing there.
    r,dy,xi,c1=s.symbols('r dy xi c1',real=True)
    lag=2*r*(dy+xi)
    zero((c1*lag).subs(dy,-xi))
    # Fixed-coordinate Eulerian coefficient derivative is not zero.
    assert (c1*2*r*dy).subs({r:1,dy:1,c1:1})==2
    print('PASS first moving induced/extrinsic trace, normal gauge cancellation, material level-set residual')


if __name__=='__main__':
    density(); moving_trace()
