"""DASHI midpoint virial. Wilson DOI 10.1103/PhysRevD.10.2445.
See Docs/physics/YMClayP408MidpointVirial20261214.md for scope.
Haar quadrature is numerical. Polynomial and oscillator checks are exact.
"""
import numpy as np
import sympy as sy
from numpy.polynomial.legendre import leggauss


def exact():
    p,q,s,h,g,k,d,t,b = sy.symbols('p q s h g k d t b', nonzero=True)
    # t = derivative of p+q; d = divergence of Hessian
    raw = g*(p+q)+h*(p*p+q*q)/2
    ward = g*(p+q+s)+h/b+(d*(p+q)+h*t+b*h*(p+q)*(p+q+s))/(2*b)
    virial = -g*s-h*(p+s/2)*(q+s/2)+h*s*s/4-(d*(p+q)+h*(t+2))/(2*b)
    assert sy.expand(raw-ward-virial)==0
    # Symmetric Mehler kernel exp(-(x-z)^2/2-k*(x^2+z^2)/4)
    # posterior z|x,y has mean (x+y)/(2+k) and variance 1/(2+k).
    x,y,z=sy.symbols('x y z')
    for mark in [z,z*z/2]:
        X,Y=x-z,y-z
        S=-k*z
        pred=virial.subs({g:mark.diff(z),h:mark.diff(z,2),p:X,q:Y,
                          s:S,b:1,d:0,t:-2}, simultaneous=True)
        diff=sy.Poly(mark.subs(z,x)+mark.subs(z,y)-2*mark-pred,z)
        m=(x+y)/(2+k)
        assert sy.cancel(diff.nth(0)+m*diff.nth(1)+(m*m+1/(2+k))*diff.nth(2))==0
    # Charge-neutral radial pair, q0+1/q0=2+k.
    u=sy.symbols('u',positive=True)
    assert sy.cancel(4*((1-u**2)/(1+u**2))**2 -
                     (4*k*(k+4)/(k+2)**2).subs(k,u+1/u-2))==0
    print('Ward cancellation and Mehler checks PASS',flush=True)


def sphere(n):
    # Haar S^3 in Hopf coordinates, radial squared uniform.
    a,w=leggauss(n)
    phase=np.arange(2*n)*np.pi/n
    u,v,t=np.meshgrid((1+a)/2,phase,phase,indexing='ij')
    z=np.stack([np.sqrt(u)*np.cos(v),np.sqrt(u)*np.sin(v),
                np.sqrt(1-u)*np.cos(t),np.sqrt(1-u)*np.sin(t)],-1).reshape(-1,4)
    return z,np.repeat(w/2,(2*n)**2)/(2*n)**2


def run(n,fixture):
    x,y,wx,wy,B,A,c,beta=fixture
    z,weights=sphere(n)
    # Two different incoming mixtures of temporal links and four spatial staples.
    def side(x,wx):
        dot=z@x.T
        W=np.exp(beta*(dot-1))*wx
        mass=W.sum(1)
        W/=mass[:,None]
        return W,mass,dot,W@x-((W*dot).sum(1))[:,None]*z
    L,l,dx,p=side(x,wx)
    R,r,dy,q=side(y,wy)
    s=B-(z@B)[:,None]*z
    prob=weights*l*r*np.exp(beta*(z@B))
    prob/=prob.sum()
    def mark(x):
        return x@c+((x@A)*x).sum(1)
    def inner(a,b):
        return (a*b).sum(1)
    normal=z@c+2*inner(z@A,z)
    grad=c+2*z@A-normal[:,None]*z
    def H(a,b):
        return 2*inner(a@A,b)-normal*inner(a,b)
    trace=2*(np.trace(A)-inner(z@A,z))-3*normal
    dh=-c-12*z@A
    def moments(x,W,dot):
        # Actual conditional second moments, including the connected part.
        val=0
        for i in range(len(x)):
            a=x[i]-dot[:,i,None]*z
            val=val+W[:,i]*H(a,a)
        return val
    raw=L@mark(x)+R@mark(y)-2*mark(z)
    rem=raw-inner(grad,p+q)-(moments(x,L,dx)+moments(y,R,dy))/2
    curvature=(2-(L*dx).sum(1)-(R*dy).sum(1))*trace
    corr=(inner(dh,p+q)+curvature)/(2*beta)
    cross=H(p+s/2,q+s/2)
    out=-inner(grad,s)+H(s,s)/4-cross+rem-corr
    first=inner(grad,p+q+s)+trace/beta
    return np.array([prob@raw,prob@out,prob@first,prob@corr,prob@cross,prob@rem])


def reflected(n):
    # Reduced S^3 star with 5 discrete pin states, two independent reflected
    # halves. A pin fixes the neighbouring electric direction. Linear marks
    # span all four link coordinates. This is not a gauge-invariant lattice.
    z,mass=sphere(n)
    rng=np.random.default_rng(6152)
    pins=rng.normal(size=(5,4))
    pins/=np.linalg.norm(pins,axis=1)[:,None]
    B=np.array([1.,0.,0.,0.])
    s=B-(z@B)[:,None]*z
    beta=2.
    F=[]; K=[]; A=[]; V=[]
    for x in pins:
        for y in pins:
            w=mass*np.exp(beta*(z@(x+y+B)))
            p=x-(z@x)[:,None]*z+s/2
            q=y-(z@y)[:,None]*z+s/2
            K.append((w*(p*q).sum(1))@z)
            F.append(w@(-s-(s*s).sum(1)[:,None]*z/4))
            A.append(w@(x+y-2*z))
            V.append(w.sum()*(x-y)/2)
    F,K,A,V=map(np.array,(F,K,A,V))
    assert np.linalg.norm(A.sum(0))>0  # no stationarity assumed on this star
    assert np.linalg.matrix_rank(V)==4
    cross=K.T@F+F.T@K
    return np.linalg.eigvalsh(cross/np.trace(A.T@A))


def radial():
    # S^3 zonal convolution. Chebyshev U_j = sin((j+1)t)/sin t.
    from scipy.special import ive
    nodes=np.arange(1,257)*np.pi/257
    c=np.cos(nodes)
    err=[]
    for b in (2.,6.,24.,64.):
        weight=(2/257)*np.sin(nodes)*np.exp(b*(c-1))
        for j in range(8):
            v=weight*np.sin((j+1)*nodes)/(j+1)
            eigen=2*ive(j+1,b)/b
            ratio=j/b+ive(j+2,b)/ive(j+1,b)
            err.extend([abs(v.sum()/eigen-1),abs((v@c)/v.sum()-ratio)])
    print('radial residual',max(err))
    assert max(err)<2e-8
    assert 7/2+ive(9,2)/ive(8,2)>1  # no contraction on arbitrary functions


def main():
    exact()
    radial()
    lo,hi=reflected(12),reflected(20)
    print("star",lo,hi)
    assert max(abs(lo-hi))<1e-7 and hi[0]<-0.4 and hi[-1]>0.03
    rng=np.random.default_rng(152)
    def units(k):
        a=rng.normal(size=(k,4))
        return a/np.linalg.norm(a,axis=1)[:,None]
    runs=[]
    for beta in (.25,1.,3.,6.):
        for quadratic in (False,True):
            a=rng.normal(size=(4,4))
            fixture=units(3),units(4),rng.random(3),rng.random(4),units(4).sum(0),(
                (a+a.T)/2 if quadratic else np.zeros_like(a)),units(1)[0],beta
            low=run(20,fixture)
            high=run(32,fixture)
            runs.append([abs(high[0]-high[1]),abs(high[2]),max(abs(low-high)),
                         abs(high[3]),abs(high[4]),abs(high[5])])
        print('beta',beta,'done',flush=True)
    errors=np.max(runs,axis=0)
    print('max acceleration, first Ward, nested differences and omission costs',errors)
    assert max(errors[:2])<1e-10 and errors[2]<1e-7 and min(errors[3:])>1e-3


if __name__=='__main__':
    main()
