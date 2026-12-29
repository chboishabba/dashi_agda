"""Sharp polar increments. Johl Brown / DASHI, ChatGPT-assisted.
See Docs/physics/YMClayP408SharpPolarIncrement20261216.md.
The SU(2) class-sector diagnostic is a one-plaquette model only.
"""
import argparse
import numpy as np
from scipy.linalg import eigh, expm
from scipy.special import ive
import sympy as sp


def close(x, y, tol=1e-9):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def symbols():
    x, y, z, t = sp.symbols("x y z t", positive=True)
    f = lambda a: sp.sqrt(t*a)/(t+a)
    g = lambda a: (t-a)/(t+a)
    assert sp.simplify(g(x)-g(y)+2*f(x)*f(y)*(x-y)/sp.sqrt(x*y)) == 0
    assert sp.simplify(t*sp.diff(f(z),t)+g(z)*f(z)/2) == 0
    assert sp.integrate(f(x)**4/t,(t,0,sp.oo)) == sp.Rational(1,6)
    assert sp.simplify((1-x)**2+4*x-(1+x)**2) == 0
    for beta in (2,4,8,16,32,64,128,256,512):
        for j in range(80):
            a = np.log(ive(j+1,beta)/ive(j+2,beta))
            assert np.arcsinh((j+1)/beta)-1e-12 <= a <= np.arcsinh((j+2)/beta)+1e-12
    print("PASS symbolic kernels and 720 Bessel enclosures", flush=True)


def one_face(beta, s, cutoff):
    # Normalized character basis, t chi_j=(chi_{j+1}+chi_{j-1})/2.
    j = np.arange(cutoff)
    O = np.eye(cutoff)-.5*(np.eye(cutoff,k=1)+np.eye(cutoff,k=-1))
    m = expm(-.5*s*O)
    c = (ive(j+1,beta)/ive(1,beta))**2
    K = (m*c**2)@m
    K /= np.linalg.norm(K,2)
    W = (c[:,None]*m)@np.linalg.matrix_power(K,7)@(m*c[None,:])
    W /= np.trace(W)
    T = c[:,None]*O/c[None,:]
    A = T-T.T
    rho = np.linalg.matrix_power(K,8)
    norm = np.trace(rho)
    rho /= norm
    delta = np.trace(rho@O@O)-np.trace(np.linalg.matrix_power(K,7)@O@K@O)/norm
    G = np.trace(W@A.T@A)
    J = np.trace(W@(T@T.T-T.T@T))/2
    close(J,delta+G/2)
    fourth = np.trace(W@np.linalg.matrix_power(A,4))
    # Charge each spin shift before adding: intentionally lossy control.
    separate = np.diag(W)@np.diag(A.T@A)
    return np.array([delta,G,fourth,separate])


def scaling():
    betas = 2.**np.arange(3,10)
    curves = []
    for beta in betas:
        for s in [0.,np.sqrt(beta),beta]:
            n = int(np.ceil(10*np.sqrt(beta)))
            x = one_face(beta,s,n)
            y = one_face(beta,s,n+24)
            scale = beta*(1+s)
            assert np.all(x>0)
            close(x[:3]*[scale,scale,scale**2],y[:3]*[scale,scale,scale**2],2e-5)
            if s==beta:
                curves.append(x)
    curves = np.array(curves)
    slopes = np.polyfit(np.log(betas[-4:]),np.log(curves[-4:]),1)[0]
    close(slopes,[-2,-2,-4,-1],.08)
    print("PASS 21 class-sector controls at two cutoffs. Fitted slopes",slopes,flush=True)
    return betas,curves


def logmat(k):
    w,v = eigh(k)
    return (v*np.log(w))@v.T


def fold(K,H,N,b,eps):
    n = N//2
    p = (n-2*b)//2
    def row(k):
        j = int(p+k*b)
        return np.linalg.matrix_power(K,j)@H@np.linalg.matrix_power(K,n-j)
    i,j,k = [row(l) for l in range(3)]
    norm = lambda x: np.linalg.norm(x)**2
    Y,Z = i-2*j+k,(i-k)/2
    reg = eps*norm(np.linalg.matrix_power(K,n))
    w,v = eigh(K)
    angle = b*np.log(w[:,None]/w[None,:])/2
    close(v.T@Y@v,-2*np.tanh(angle)*(v.T@Z@v))
    close(norm(Z),norm(Y)/4+norm(row(.5)-row(1.5)))
    return (norm(Y)+reg)/(norm(Z)+reg)


def curvature():
    rng = np.random.default_rng(408)
    nodes,weights = np.polynomial.legendre.leggauss(128)
    t = (1+nodes)/(1-nodes)
    weights = weights*2/((1-nodes)**2*t)
    ratios = []
    for i in range(40):
        lam = np.exp(-rng.uniform(0,3,size=6))
        if i%2:
            lam[0] = lam[1]
        a = rng.standard_normal((6,6))
        a = (a+a.T)/5
        G = (lam[:,None]-lam[None,:])*a/np.sqrt(lam[:,None]*lam[None,:])
        S = np.diag(np.sqrt(lam))
        L1,L2,skew = [np.zeros_like(a) for _ in range(3)]
        for s,w in zip(t,weights):
            d = np.diag(np.sqrt(lam*s)/(s+lam))
            B = np.diag((s-lam)/(s+lam))
            L1 += w*d@a@d
            L2 += w*d@a@B@a@d
            term = d@d@G@d@a@d
            skew += w*(term+term.T)
        close(L2,skew)
        step = .003
        ks = [S@expm(j*step*a)@S for j in [-2,-1,0,1,2]]
        vals = np.array([logmat(k) for k in ks])
        close(L1,np.einsum('i,ijk->jk',[1,-8,0,8,-1],vals)/(12*step),2e-8)
        close(L2,np.einsum('i,ijk->jk',[-1,16,-30,16,-1],vals)/(12*step**2),2e-8)
        for N in [2,4,16,32]:
            p = lam**N/np.sum(lam**N)
            delta = np.sum(p[:,None]*(1-lam[None,:]/lam[:,None])*a*a)
            ratio = (p@np.diag(L2))/delta
            assert 1/3-1e-10 <= ratio <= 2+1e-10
            ratios.append(ratio)
            # u=w=1/4 gives Schatten 2 from two Schatten 4 costs.
            h = np.diag(p**.25)
            s4 = lambda x: np.linalg.norm(np.linalg.svd(x,compute_uv=False),4)
            assert np.linalg.norm(h@L2@h) <= s4(h@G)*s4(h@a)/3+1e-12
        H = rng.normal(size=(6,6))
        for k in ks:
            ratio = fold(k,H,24,2,.01)
            assert 0 < ratio < 4
    print("PASS 40 logarithm Hessians, 160 weighted estimates and 200 folds. Thermal ratios",
          min(ratios),max(ratios),flush=True)


def ordered():
    """Check the signed ordered integrals against centered differences."""
    rng = np.random.default_rng(167)
    r,weights = np.polynomial.legendre.leggauss(28)
    r = (r+1)/2
    weights = weights/2
    for case in range(12):
        energy = rng.uniform(-1,1,size=4)
        if case % 2:
            energy[0] = energy[1]
        L = np.diag(energy)
        gap = energy[:,None]-energy[None,:]
        score = rng.normal(size=(4,4))/4
        score += score.T.copy()
        g = np.divide(gap/2,np.sinh(gap/2),out=np.ones_like(gap),where=gap!=0)
        G = 2*np.sinh(gap/2)*score
        B = score*g
        nu = .4
        chi = np.exp(-(gap/nu)**2)
        dn = np.divide(1-chi,gap**2,out=np.full_like(gap,1/nu**2),where=gap!=0)
        z = rng.normal(size=(4,4))
        dz = rng.normal(size=(4,4))
        t = (-1)**case*(.5+case/4)
        factor = lambda x: np.exp(-1j*x*gap)
        integ = lambda x: np.divide(1-factor(x),1j*gap,
                                      out=np.full_like(gap,x,dtype=complex),where=gap!=0)
        close(integ(t)*(1-chi)*B,(1-factor(t))/1j*g*g*dn*G)
        comm = lambda a,b:a@b-b@a
        def term(x):
            left = comm(factor(x)*B,factor(t)*z)
            right = comm(integ(x)*B,z)
            return np.vdot(left,right)
        triangle = sum(w*t*term(x*t) for x,w in zip(r,weights))
        cross = np.vdot(factor(t)*dz,comm(integ(t)*B,z))
        predicted = 8*(triangle-2j*cross).real
        def value(e):
            u = expm(1j*t*(L+e*B))
            q = z+e*dz
            return -4*np.vdot(q,u@q@u.conj().T).real
        base = -8*np.vdot(dz,factor(-t)*dz).real
        step = .001
        values = [value(step*j) for j in range(-2,3)]
        actual = np.dot([-1,16,-30,16,-1],values)/(12*step**2)-base
        close(predicted,actual,2e-6)
    print("PASS 12 signed triangles, both time directions, resonance and primitive",flush=True)


def cyclic():
    rng = np.random.default_rng(205)
    for n in [2,4,8,13,24]:
        x = rng.uniform(size=(5,5))
        k = x@x.T+np.eye(5)
        k /= np.linalg.norm(k,2)
        powers = [np.linalg.matrix_power(k,j) for j in range(n+1)]
        marks = rng.normal(size=(5,3))
        c = np.array([marks.T@(powers[j]*powers[n-j].T)@marks
                      for j in range(n)])/np.trace(powers[n])
        lap = np.roll(c,-1,axis=0)+np.roll(c,1,axis=0)-2*c
        assert np.linalg.eigvalsh(lap[1:]).min() > -1e-10
        close(lap.sum(axis=0),0)
        for _ in range(12):
            w = rng.normal(size=(n,3))
            q = np.roll(w,1,axis=0)-w
            var = sum(q[t]@c[j]@q[(t+j)%n] for t in range(n) for j in range(n))
            diff = lambda t,j: w[t]-w[(t+j)%n]
            check = sum(diff(t,j)@lap[j]@diff(t,j)/2 for t in range(n) for j in range(1,n))
            close(var,check)
            assert var <= -2*sum(v@lap[0]@v for v in w)+1e-10
    print("PASS 60 cyclic signed profiles, including the two-row return",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--plot")
    args = parser.parse_args()
    symbols()
    curvature()
    ordered()
    cyclic()
    beta,data = scaling()
    if args.plot:
        import matplotlib.pyplot as plt
        fig,axes = plt.subplots(1,2,figsize=(9,3.6),layout="constrained")
        axes[0].loglog(beta,data[:,3],"s-",label="Separate shifts")
        axes[0].loglog(beta,data[:,1],"o-",label="Coherent skew")
        axes[0].set(title="Loss from bounding shifts early",ylabel="Second moment")
        axes[1].semilogx(beta,data[:,0]*beta**2,"o-",label="Increment × β²")
        axes[1].semilogx(beta,data[:,1]*beta**2,"s-",label="Skew Gram × β²")
        axes[1].set(title="Scaled row estimates")
        for ax in axes:
            ax.set_xlabel("β")
            ax.legend()
            ax.grid(alpha=.2)
        fig.suptitle("SU(2) one-plaquette character diagnostic · period 8")
        fig.savefig(args.plot,dpi=120)
