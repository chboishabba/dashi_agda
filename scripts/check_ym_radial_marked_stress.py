"""Local controls for RMS1–11, Johl Brown / DASHI, ChatGPT-assisted.
Analytical source Docs/physics/YMClayP408RadialMarkedStress20261216.md.
"""
import argparse
from math import pi
import numpy as np
from scipy.special import ive
import sympy as sp


def algebra():
    B, X, t, C, n, z, A, g = sp.symbols("B X t C n z A g", positive=True)
    P = (B**2-(B-X)**2-t)/2
    assert sp.expand(X**2+2*P+t-3*(B-X)-(2*B+3)*X+3*B) == 0
    assert sp.expand(P/B-X+(X**2+t)/(2*B)) == 0
    expr = z/A-3-z*A
    deriv = z*(expr.diff(z)+expr.diff(A)*(1-3*A/z-A**2))
    assert sp.cancel(deriv-3+(2+2*z*A+expr)*expr) == 0
    assert sp.simplify(C/(2*B+3)-n-n*(n-2*B-1)/(2*B+3)).subs(C,n*(n+2)).expand().simplify() == 0
    c, d, m = sp.symbols("c d m")
    radial = c-d/(2*B+3)
    dispersion_cov = (1+3/(2*B))*c-(m+d)/(2*B)
    assert sp.cancel(radial-dispersion_cov-m/(2*B)+3*c/(2*B)-3*d/(2*B*(2*B+3))) == 0
    # Log-ratio curvature with a constant regularizer and moving marks.
    t, eps = sp.symbols("t eps", positive=True)
    E, M = (sp.Function(name)(t) for name in ("E","M"))
    tau = lambda w: 4*t*sp.diff(w,t)
    curvature = lambda w: tau(tau(w))/(w+eps)-(tau(w)/(w+eps))**2
    assert sp.cancel(tau(tau(sp.log((E+eps)/(M+eps))))-curvature(E)+curvature(M)) == 0
    print("PASS Ward, dispersion and Riccati identities", flush=True)


def sphere():
    th = np.arange(1, 1025)*pi/1025
    x = np.cos(th)
    rng = np.random.default_rng(408)
    maxerr = 0.
    total = 0
    correction = []
    for B in (2., 5., 16., 64., 128.):
        for r in (0., B/9, B/2, B*.91, B):
            p = np.sin(th)**2*np.exp(r*(x-1))
            p /= p.sum()
            K = ((B-r*x)**2+B**2-r**2)/(2*B+3)
            a = p@x
            for n in range(13):
                w = np.sin((n+1)*th)/((n+1)*np.sin(th))
                lam = ive(n+1,r)/ive(1,r) if r else float(n==0)
                ell = n + r*(ive(n+2,r)/ive(n+1,r)-a) if r else float(n)
                j = n*(n+2)/(2*B+3)-ell
                assert -1e-10 <= ell <= n+1e-10
                if n == 1:
                    assert j < 0
                    if r == B:
                        correction.append(-j*B**2)
                if n > 2*B+1:
                    assert j > 0
                h = (B-r*a-3*B/(2*B+3)+j)*lam
                err = max(abs(p@w-lam), abs(p@(K*w)-h))
                maxerr = max(err,maxerr)
                assert err < 1e-10
                total += 1
    # Actual centering on a mixture, with two spins and both signs.
    for _ in range(100):
        B = rng.uniform(4,30)
        weights = rng.dirichlet(np.ones(5))
        rows = []
        for r in rng.uniform(.1,B,5):
            p = np.sin(th)**2*np.exp(r*(x-1))
            p /= p.sum()
            K = ((B-r*x)**2+B**2-r**2)/(2*B+3)
            a = ive(2,r)/ive(1,r)
            w = rng.normal(size=3)[:,None]*np.array([np.ones_like(x),x,(4*x*x-1)/3])
            j = np.array([n*(n+2)/(2*B+3)-n-r*(ive(n+2,r)/ive(n+1,r)-a) for n in range(3)])
            W = w.sum(axis=0)
            rows.append([p@W,p@K,p@(K*W),-r*a,-r*a*(p@W),j@(w@p)])
        m,k,mk,h,mh,jw = weights@np.array(rows)
        assert abs((mk-m*k)-(mh-m*h+jw)) < 1e-10
    print(f"PASS {total} star quadratures, max error {maxerr:.2g}, 100 connected mixtures, "
          f"aligned fundamental scaled correction {correction[-1]:.5f}", flush=True)


def cutoff():
    for beta in (1, 1.2, 4, 8, 32, 128, 1024):
        n = np.arange(1,4097)
        c = n*(n+2)
        cost = np.minimum(c/beta,n)
        bound = np.cumsum((2*n+1)/(12*beta+2*n+1))
        assert np.all(bound >= cost/15-1e-13)
        assert np.all(c <= beta*cost+3*cost**2)
        lam = ive(n+1,6*beta)/ive(1,6*beta)
        assert np.all(lam <= np.exp(-cost/15)+1e-13)
    print("PASS 28672 spin bounds", flush=True)


def dispersion(plot):
    # Literal periodic abelian links, nonlinear dispersion before linearization.
    for space,time in [(pi,0),(pi/3,pi),(pi/3,pi/3),(2*pi/3,pi)]:
        i,j = np.indices((6,6))
        x,y = 4*np.sin(space/2)**2,4*np.sin(time/2)**2
        for s,beta in [(1,1),(.25,2)]:
            B = [4*s+2*beta]*3+[6*beta]
            for axis in (0,1):
                v = np.zeros((4,6,6))
                v[axis] = 1e-4*np.cos(space*(i+.5*(axis==0))+time*j+.23)
                def shift(f,mu,step):
                    return np.roll(f,-step,axis=0 if mu==0 else 1) if mu in (0,3) else f
                response = 0
                for mu in range(4):
                    staples = []
                    for nu in range(4):
                        if mu == nu:
                            continue
                        c = beta if 3 in (mu,nu) else s
                        angle = v[mu]+shift(v[nu],mu,1)-shift(v[mu],nu,1)-v[nu]
                        staples.extend([(c,angle),(c,-shift(angle,nu,-1))])
                    for k,(c,a) in enumerate(staples):
                        for d,b in staples[:k]:
                            response += (1 if mu<3 else -1)*c*d*np.sum(2*np.sin((a-b)/2)**2)/B[mu]
                want = (2*s*x-(s*x+beta*y)**2/(2*B[0]) if axis else
                        beta**2*y*(x/B[3]-y/B[0])/2)
                assert abs(response/(v*v).sum()-want) < 2e-6
    print("PASS 16 periodic momentum controls", flush=True)
    if plot:
        import matplotlib.pyplot as plt
        x,y = np.meshgrid(np.linspace(0,12,301),np.linspace(0,4,161))
        fig,axes = plt.subplots(1,2,figsize=(8,3.3),layout="constrained")
        for ax,q,title in zip(axes,[2*x-(x+y)**2/12,y*(x-y)/12],["Transverse","Longitudinal"]):
            ax.contourf(x,y,q,levels=[-40,0,40],colors=["#c84832","#2e6e94"])
            ax.contour(x,y,q,levels=[0],colors="black")
            ax.set(title=title,xlabel="Squared spatial lattice momentum",ylabel="Squared time momentum")
        fig.suptitle("Flat isotropic dispersion    ·    red negative, blue positive")
        fig.savefig(plot,dpi=110)


def folded():
    for n in (24, 36):
        for x,s,beta in [(1.,1.,1.), (.1,.2,3.), (2.,.3,1.1)]:
            mat = np.eye(n)
            shift = np.roll(mat,1,axis=0)
            prec = s*x*mat+beta*(2*mat-shift-shift.T)
            cov = np.linalg.inv(prec)
            omega = np.arccosh(1+s*x/(2*beta))
            tt = np.arange(n)
            pred = (np.exp(-omega*tt)+np.exp(-omega*(n-tt)))/(2*beta*np.sinh(omega)*(-np.expm1(-omega*n)))
            assert np.max(abs(cov[0]-pred)) < 1e-12
            for b in (1, 2, 3):
                t = 2*b+1
                def moments(seq):
                    def delta(v):
                        return np.roll(v,b)+np.roll(v,-b)-2*v
                    return np.array([delta(seq)[t],delta(delta(seq))[t]])
                d,e = moments(2*cov[0]**2)
                assert np.isclose(e/d,4*np.sinh(b*omega)**2,rtol=1e-7)
                def insert(Q):
                    # Wick contraction of q_0^2 q_t^2 against q^T Q q
                    a = cov@Q@cov
                    return moments(2*(a[0,0]*np.diag(cov)+cov[0,0]*np.diag(a)+4*a[0]*cov[0]))
                assert np.max(abs(insert(prec@prec))) < 1e-11
                qd,qe = insert(2*s*x*mat-prec@prec/(2*(4*s+2*beta)))
                expected = b*x/(beta*np.sinh(omega)*np.tanh(b*omega))
                assert np.isclose(-(qe/e-qd/d)/(4*s),expected,rtol=1e-6)
    print("PASS 18 folded periodic force and ratio tests", flush=True)


def adjacent():
    # Axial exterior fields. Integrate both Haar latitudes and the
    # relative S² angle (uniform cosine) without using the Ward identity.
    t = np.arange(1,49)*pi/49
    x = np.cos(t)[:,None,None]
    y = np.cos(t)[None,:,None]
    w = 2*np.sin(t)**2/49
    angle, wa = np.polynomial.legendre.leggauss(36)
    c = x*y+np.sin(t)[:,None,None]*np.sin(t)[None,:,None]*angle
    ref = w[:,None,None]*w[None,:,None]*wa/2
    errors = []
    for gamma in (.2,1.,3.,7.):
        rows = []
        for a,b in [(0.,0.),(2.,-3.),(5.,5.),(-1.,.25)]:
            a,b = a*gamma,b*gamma
            prob = ref*np.exp(a*x+b*y+gamma*c)
            prob /= prob.sum()
            mean = lambda f: np.sum(prob*f)
            B = 6*gamma
            d = 2*B+3
            ze,zf = a*x+gamma*c,b*y+gamma*c
            xe,xf = B-ze,B-zf
            ke = (xe**2+B**2-a*a-gamma**2-2*a*gamma*y)/d
            kf = (xf**2+B**2-b*b-gamma**2-2*b*gamma*x)/d
            off = (gamma**2*(4+2*c*c)-gamma*c*(9+6*d))/d**2
            diag = (6*ze**2+3*ze-6*d*ze)/d**2
            errors.extend([abs(mean(ke*kf-xe*xf-off+3*B/d*(xe+xf)-(3*B/d)**2)),
                           abs(mean(ke**2-xe**2-diag+6*B/d*xe-(3*B/d)**2))])
            rows.append([mean(f) for f in (xe,xf,ke,kf,xe*xf,ke*kf,off)])
        weights = np.array([.2,.1,.4,.3])
        mark = np.array([1.,-2.,3.,-4.])
        raw = weights@np.array(rows)
        cov = ((mark-weights@mark)*weights)@np.array(rows)
        errors.append(abs(cov[5]-cov[2]*raw[3]-cov[3]*raw[2]-cov[4]+cov[0]*raw[1]+cov[1]*raw[0]-cov[6]))
    assert max(errors)<1e-9, max(errors)
    print(f"PASS 36 mixed and diagonal Haar checks, worst error {max(errors):.3g}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--plot")
    args = parser.parse_args()
    algebra()
    sphere()
    cutoff()
    dispersion(args.plot)
    folded()
    adjacent()
