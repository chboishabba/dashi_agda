"""CSK controls. Johl Brown / DASHI, ChatGPT-assisted.
See Docs/physics/YMClayP408CollectiveSkew20261216.md.
"""
from argparse import ArgumentParser
from math import comb, factorial
import numpy as np
import sympy as sp
from scipy.linalg import eigh, expm
from scipy.special import ive


def close(a, b, tol=1e-9):
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)


def exact():
    # Noncommuting interacting weights. Rational data, all moments at
    # one original period, checked against the actual joint endpoint law.
    x = sp.Matrix([[0, 1], [1, 0]])
    I = sp.eye(2)
    flip = lambda a, b: sp.kronecker_product(a, b)
    had = sp.Matrix([[1, 1], [1, -1]])
    Q = flip(had, had)/2
    root = sp.diag(1, sp.Rational(1,2), sp.Rational(2,3), sp.Rational(1,3))
    O = 2*flip(x,I)-3*flip(I,x)+flip(x,x)
    for seed in range(1, 5):
        M = Q*sp.diag(1,2,seed,3)*Q.T
        K = M*root**2*M
        N = 2*seed+2
        z = sp.trace(K**N)
        W = root*M*K**(N-1)*M*root/z
        T = root*O*root.inv()
        X = T-T.T
        assert X != sp.zeros(4)
        joint = (Q*K*Q.T).multiply_elementwise(Q*K**(N-1)*Q.T)/z
        vals = (Q*O*Q.T).diagonal()
        lie, jets = [X], [sp.eye(4)]
        for m in range(1, 11):
            lie.append(lie[-1]*T.T-T.T*lie[-1])
            jets.append(sum((comb(m-1,r)*lie[r]*jets[m-1-r] for r in range(m)),sp.zeros(4)))
            direct = sum(((-1)**j*comb(m,j)*(T.T)**j*T**(m-j) for j in range(m+1)),sp.zeros(4))
            assert jets[-1] == direct
            projected = sp.trace(W*direct)
            assert projected == sum(joint[i,j]*(vals[j]-vals[i])**m for i in range(4) for j in range(4))
            if m % 2 == 0:
                n = m//2
                leading = (-1)**n*sp.trace(W*(X**n).T*X**n)
                assert sp.trace(W*X**m) == leading and projected >= 0
                if n%2:
                    assert projected-leading >= -leading > 0
    print("PASS 40 exact matrix jets through order ten, endpoint moments and skew signs",flush=True)


def spnorm(a,r):
    return np.linalg.norm(np.linalg.svd(a, compute_uv=False),r)


def curvature():
    rng = np.random.default_rng(1589)
    nodes,weights = np.polynomial.legendre.leggauss(112)
    vals = (1+nodes)/(1-nodes)
    weights = weights*2/((1-nodes)**2*vals)
    for case in range(36):
        lam = np.exp(-rng.uniform(0,3,size=6))
        if case%2:
            lam[0] = lam[1]
        w = np.log(lam[:,None]/lam[None,:])
        O = rng.normal(size=(6,6))
        O = (O+O.T)/2
        G = 2*np.sinh(w/2)*O
        V = np.cosh(w/2)*O
        T = np.exp(w/2)*O
        close(V-O,.5*np.tanh(w/4)*G)
        close(G@V-V@G,T@T.T-T.T@T)
        direct = np.zeros_like(O)
        # Independent three-index evaluation of the polar replacement
        # in the original resolvent integral. Collapse the O frequency
        # by setting the two corresponding log energies equal.
        local = np.zeros_like(O)
        collapsed = np.zeros_like(O)
        remainder = np.zeros_like(O)
        for s,weight in zip(vals,weights):
            D = np.diag(np.sqrt(s*lam)/(s+lam))
            direct += weight*D@O@np.diag((s-lam)/(s+lam))@O@D
            first = D@D@G@D@O@D
            shifted = D@D@G@V@D@D
            collapsed += weight*D@D@(T@T.T-T.T@T)@D@D
            local += weight*(shifted+shifted.T)
            remainder += weight*(first-shifted+(first-shifted).T)
        close(local,collapsed)
        close(direct,local+remainder)
        p = lam**24/np.sum(lam**24)
        for t in [.2,2.,36.,100.]:
            change = (np.exp(1j*t*w)-1)*O
            for r in (2,4,8):
                bound = abs(t)*spnorm(p[:,None]**(1/r)*G,r)
                assert spnorm(p[:,None]**(1/r)*change,r)<=bound+1e-9
    print("PASS 36 log curvature controls and 432 weighted modular differences",flush=True)


def face(beta,cut):
    # One SU(2) plaquette in the gauge-invariant character sector.
    # This is a scaling diagnostic, not four-dimensional equilibrium.
    lab = np.arange(cut)
    O = np.eye(cut)-.5*(np.eye(cut,k=1)+np.eye(cut,k=-1))
    M = expm(-beta*O/2)
    root = (ive(lab+1,beta)/ive(1,beta))**2
    K = (M*root**2)@M
    K /= np.linalg.norm(K,2)
    W = (root[:,None]*M)@np.linalg.matrix_power(K,7)@(M*root[None,:])
    W /= np.trace(W)
    T = root[:,None]*O/root[None,:]
    X = beta*(T-T.T)
    # Use a positive factor of W to avoid a spurious negative high moment.
    U = root[:,None]*M@np.linalg.matrix_power(K,3)@M*root[None,:]
    U /= np.linalg.norm(U)
    close(U@U.T,W,1e-8)
    return np.array([np.linalg.norm(np.linalg.matrix_power(X,n)@U)**2 for n in range(4)])


def scale():
    beta = np.array([8,16,32,64,128,256],dtype=float)
    m = []
    for b in beta:
        n = int(9*np.sqrt(b))
        small = face(b,n)
        large = face(b,n+24)
        close(small,large,1e-5)
        m.append(large)
    m = np.array(m)
    # Exact tensor-product summation for equal normalized coefficients.
    # Sixth moment: partitions 6,4+2,2+2+2. Odd moments vanish by skew.
    counts = np.array([1,2,4,8,16,32,64,128])
    a,b,c = m[-1,1:]
    sixth = (counts*c+15*counts*(counts-1)*a*b+
             15*counts*(counts-1)*(counts-2)*a**3)/counts**3
    assert np.all(sixth>0) and max(sixth)<100*min(sixth)
    print("PASS 6 class-sector cut comparisons and product controls",flush=True)
    return beta,m,counts,sixth


def bridge():
    rng = np.random.default_rng(214)
    for n in (8,12,20):
        for _ in range(8):
            h = rng.uniform(.1,1,size=(5,5))
            K = h@h.T+np.eye(5)
            K /= np.linalg.norm(K,2)
            O = np.diag(rng.normal(size=5))
            H = np.diag(rng.uniform(-1,1,size=5))
            lam,V = eigh(K)
            power = lambda k: (V*(lam**k))@V.T
            Z = np.sum(lam**n)
            delta = np.trace((power(n)@O@O-power(n-1)@O@K@O))/Z
            comm = lambda a,b: a@b-b@a
            mid = power(n//2)
            cap = np.linalg.norm(comm(O,mid))**2/Z
            assert cap <= 2*n*delta+1e-10
            for j in range(1,n//2):
                B = power(j)@H@power(n//2-j)
                assert np.linalg.norm(comm(O,B))**2/Z <= cap+1e-10
            # A commuting transfer can still act on a noncommuting mark.
            # Such a mark violates the literal endpoint kernel hypothesis.
    K = np.eye(2)
    O = np.diag([1.,-1.])
    assert not comm(O,K).any() and comm(O,K[::-1]).any()
    print("PASS 24 original periodic bridge controls",flush=True)


def response():
    # Enumerate a reflected ring. Differentiate the uncentred ratio
    # directly and independently evaluate the centred half formula.
    from itertools import product
    t = sp.Symbol("t")
    K = ((3,1),(1,2))
    eps = sp.Rational(1,13)
    sums = [0,0]
    rows = []
    for x in product(range(2),repeat=8):
        wt = sp.prod(K[x[i-1]][a] for i,a in enumerate(x))
        a,b = sum(x[:4]),sum(x[4:])
        def marks(y):
            p,q,r = [v*(1+t*v)+t**2*(v+1) for v in y[:3]]
            return (p-2*q+r,(p-r)/2,sp.sqrt(eps))
        u,v = marks(x),marks(x[::-1])
        rows.append((wt,a,b,u,v))
        for j in range(2):
            sums[j] += wt*(1+(a+b)*t+(a+b)**2*t**2/2)*(u[j]*v[j]+eps)
    def jet(f):
        return [f.subs(t,0),f.diff(t).subs(t,0),f.diff(t,2).subs(t,0)]
    e,m = map(jet,sums)
    R = e[0]/m[0]
    Rp = (e[1]-R*m[1])/m[0]
    target = e[2]-R*m[2]-2*m[1]*Rp
    drift = m[1]/(2*m[0])
    gram = residual = 0
    for wt,a,b,u,v in rows:
        for factor,l,r in zip((1,-R,1-R),u,v):
            h,i,j = jet(l)
            k,d,f = jet(r)
            gram += 4*wt*factor*(i+(a-drift)*h)*(d+(b-drift)*k)
            residual += wt*factor*(j*k+h*f-2*i*d+2*(i*k-h*d)*(a-b)+h*k*(a-b)**2)
    assert gram+residual == target and gram and residual and Rp
    # Move both cuts to integer slices. Marks strictly inside a half
    # now use rows 1,2,3 and 7,6,5. Recompute the ratio for these marks.
    sums = [0,0]
    groups = {}
    for x in product(range(2),repeat=8):
        wt = sp.prod(K[x[i-1]][a] for i,a in enumerate(x))
        u,v = marks(x[1:4]),marks(x[7:4:-1])
        for j in range(2):
            sums[j] += wt*(1+sum(x)*t+sum(x)**2*t**2/2)*(u[j]*v[j]+eps)
        A = sum(x[1:4])+sp.Rational(x[0]+x[4],2)
        groups.setdefault((x[0],x[4]),[]).append((wt,A,list(map(jet,u))))
    e,m = map(jet,sums)
    R = e[0]/m[0]
    drift = m[1]/(2*m[0])
    rhs = 0
    for group in groups.values():
        mass = sum(w for w,A,u in group)
        avg = lambda fn: sum(w*fn(A,u) for w,A,u in group)/mass
        mu = avg(lambda A,u:A)
        v2 = avg(lambda A,u:(A-mu)**2)
        c = mu-drift
        for j,factor in enumerate((1,-R,1-R)):
            h = avg(lambda A,u:u[j][0])
            k = avg(lambda A,u:u[j][1]+(A-mu)*u[j][0])
            l = avg(lambda A,u:u[j][2]+2*(A-mu)*u[j][1]+((A-mu)**2-v2)*u[j][0])
            rhs += mass*factor*(2*k*k+2*l*h+8*c*k*h+(4*c*c+2*v2)*h*h)
    assert rhs == e[2]-R*m[2]-4*drift*(e[1]-R*m[1]) and rhs
    print("PASS exact four conditional seam laws",flush=True)
    print("PASS exact moving normalized response on 256 histories",flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--plot")
    args = parser.parse_args()
    exact()
    curvature()
    bridge()
    response()
    beta,m,count,sixth = scale()
    if args.plot:
        import matplotlib.pyplot as plt
        fig,ax = plt.subplots(1,2,figsize=(9,3.8),layout="constrained")
        for n in (1,2,3):
            ax[0].semilogx(beta,m[:,n]**(1/(2*n)),"o-",label=f"Order {2*n}")
        ax[0].set(xlabel="β",ylabel="β × moment root",title="One plaquette · SU(2) character basis")
        ax[0].legend()
        ax[1].loglog(count,sixth**(1/6),"o-",label="Collective")
        ax[1].loglog(count,sixth[0]**(1/6)*np.sqrt(count),"--",label="Triangle bound")
        ax[1].set(xlabel="Independent factors",ylabel="β × sixth moment root",title="Unit ℓ² coefficients · product control")
        ax[1].legend()
        for a in ax:
            a.grid(alpha=.2)
        fig.savefig(args.plot,dpi=120)
