"""TG133 CJ1–12. See Docs/physics/YMClayP408CoherentCutJets20261214.md.
Finite checks of the slot cancellation, coherent channels and collar cost.
"""
import itertools as it
import numpy as np
import sympy as sp


def slots():
    # Three-site ternary Haar group, centered skew derivatives.
    x = np.indices((3,3,3))
    w = (1+x[0]+2*x[1])*(2+x[2]**2)
    def d(a,i):
        return np.roll(a,1,i)-np.roll(a,-1,i)
    def pair(i,j):
        return d(d(w,j),i)
    denom = int(sp.ilcm(*(int(z) for z in w.flat)))
    count = 0
    for i,j,k,l in it.product(range(3),repeat=4):
        if {i==2,j==2} == {k==2,l==2}:
            continue
        # At least one slot component belongs to only one matrix factor.
        assert (pair(i,j)*pair(k,l)*(denom//w)).sum()==0
        count += 1
    print(count,"one-factor component cancellations PASS",flush=True)


def channels():
    # Two heated angles with a binary suffix. Density and marked numerator
    # include a weak mixed Fourier mode, so diagonal-only tests cannot suffice.
    n = 65
    x,y = np.meshgrid(*([np.arange(n)*2*np.pi/n]*2),indexing="ij")
    z = np.array([-1.,1.])[:,None,None]
    p = 1+.2*np.cos(x+y)+.23*z*np.sin(x)+.15*z*np.sin(y)
    h = .17*np.cos(x-y)+.21*z*np.cos(y)+.14*np.sin(x)
    a,b = np.meshgrid(*([np.fft.fftfreq(n)*n]*2),indexing="ij")
    freq = np.stack([a,b])
    def apply(f,m):
        return np.fft.ifft2(m*np.fft.fft2(f)).real
    def grad(f):
        return apply(f,1j*freq[:,None])
    def hess(f):
        return apply(f,-freq[:,None,None]*freq[None,:,None])
    def outer(u,v):
        return u[:,None]*v[None,:]
    def avg(f):
        return f.mean(axis=(-1,-2,-3))
    def close(u,v):
        np.testing.assert_allclose(u,v,atol=3e-9,rtol=1e-7)
    def old(f):
        return f.mean(axis=-3,keepdims=True)
    mixed = []
    for t in [0,.01,.3,1.]:
        initial = np.exp(-t*(a*a+b*b))
        P,H = apply(p,initial),apply(h,initial)
        r = old(P)
        m = old(H)/r
        f = H/P
        g = f-m
        v,D = grad(m),grad(f)
        s = grad(np.log(P/r))
        A = avg(P*outer(D-v,D-v))
        C = avg(P*g*outer(v,s))
        G = avg(P*outer(D,D))-avg(r*outer(v,v))
        close(G,A-C-C.T)
        mixed.append(G[0,1])
        # In the flat model the final score is grad log P.
        T = grad(np.log(P))
        cov = old(P*outer(T,T))/r-outer(grad(np.log(r)),grad(np.log(r)))
        close(cov,hess(np.log(r))-old(P*hess(np.log(P)))/r)
        lap = np.trace(hess(m),axis1=0,axis2=1)+(grad(np.log(r))*v).sum(0)
        lhs = avg(P*(v*s).sum(0)**2)
        rhs = avg(r*((hess(m)**2).sum((0,1))-lap**2))-avg(
            P*(outer(v,v)*hess(np.log(P))).sum((0,1)))
        close(lhs,rhs)
        for angle in np.arange(16)*np.pi/16:
            u = np.array([np.cos(angle),np.sin(angle)])
            def innovation(step):
                heat = np.exp(-step*(u[0]*a+u[1]*b)**2)
                pt,ht = apply(P,heat),apply(H,heat)
                return (pt*(ht/pt-old(ht)/old(pt))**2).mean()
            # Forward stencil, never apply backward heat to a rough field.
            eps = 1e-5
            close((-3*innovation(0)+4*innovation(eps)-innovation(2*eps))/(2*eps),
                  -2*u@G@u)
    assert max(abs(np.array(mixed)))>1e-4
    print("64 directional jets and four posterior Hessian identities PASS",mixed,flush=True)


def collars():
    ct,d,v,w,b = sp.symbols("ct d v w b", positive=True)
    cost = ct*(v-w)**2+(d+b)*w**2
    assert sp.factor(cost-ct*(d+b)*v**2/(ct+d+b)-
                     (ct+d+b)*(w-ct*v/(ct+d+b))**2)==0
    assert (5*sp.eye(3)-sp.ones(3)).eigenvals()=={2:1,5:2}
    for d in [2.,5.]:
        for ct in [.33,.75,1.]:
            b = ct
            for length in range(2,33):
                b = ct*(d+b)/(ct+d+b)
                q = np.diag(np.full(length-1,d+2*ct))
                q -= ct*(np.eye(length-1,k=1)+np.eye(length-1,k=-1))
                np.testing.assert_allclose(b,ct-ct**2*np.linalg.inv(q)[0,0],atol=1e-13)
            np.testing.assert_allclose(d+2*b,np.sqrt(d*d+4*ct*d))
    print("symbolic minimization and 186 direct collar solves PASS",flush=True)


if __name__ == "__main__":
    slots()
    channels()
    collars()
