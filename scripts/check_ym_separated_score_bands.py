"""SBd1–11. Local algebra and transfer controls, Johl Brown / DASHI.
See Docs/physics/YMClayP408SeparatedScoreBands20261216.md.
"""
import argparse
import numpy as np
import sympy as sp


def check(x, y, tol=2e-9):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def comm(x, y):
    return x@y-y@x


def symbolic():
    x, y, a, b = sp.symbols('x y a b', positive=True)
    q = sp.sqrt(x*y)/(x-y)
    assert sp.simplify(sp.sqrt(x*y)+q*(y-x)) == 0
    assert sp.cancel(1+2*y/(x-y)-(x+y)/(x-y)) == 0
    for m in range(1, 10):
        g = lambda z: sum(z**k for k in range(m))
        assert sp.cancel((g(a*b)-g(b))/(a-1) -
                         sum(a**j*b**k for k in range(m) for j in range(k))) == 0
    # Folded logarithm, including the negative slope square.
    t = sp.symbols("t",real=True)
    h = sp.Function("h")(t)
    v = sp.log(4*sp.sinh(h/2)**2)
    assert sp.simplify(sp.diff(v,t,2)-sp.diff(h,t,2)/sp.tanh(h/2)+
                       sp.diff(h,t)**2/(2*sp.sinh(h/2)**2)) == 0
    print("PASS symbolic rotation and ordered divided differences", flush=True)


def rotate(lam, A, rho):
    S = np.diag(np.sqrt(lam))
    K = S@S
    index = np.floor(-np.log(lam)/rho).astype(int)
    near = abs(index[:,None]-index[None,:]) <= 1
    gap = lam[:,None]-lam[None,:]
    inv = np.divide(1.,gap,out=np.zeros_like(gap),where=~near)
    g = S@inv@S
    Q = g*A
    D = inv*A*lam[None,:]
    F = A*near
    B = A@A+D@(A+F)+(A+F)@D.T
    R = g*B
    C = near*B
    V = 2*D+A-F
    check(Q,-Q.T)
    check(R,-R.T)
    check(C,near*(F@F+comm(V,A+F)/2))
    check(S@A@S+comm(Q,K),S@F@S)
    check(S@A@A@S+comm(Q,S@(A+F)@S)-gap*R,S@C@S)
    return F,C,Q,R,V,near


def mul(x,y):
    a,b,c = x
    d,e,f = y
    return a@d,b@d+a@e,c@d+2*b@e+a@f


def product(seq, n):
    I = np.eye(n)
    out = I,0*I,0*I
    for x in seq:
        out = mul(out,x)
    return out


def geom(m,x):
    if abs(x)<1e-13:
        return float(m)
    return np.expm1(m*x)/np.expm1(x)


def arc(lam,F,C,m):
    n = len(lam)
    gaps = np.log(lam[:,None]/lam[None,:])
    a = np.zeros_like(F)
    d = np.zeros_like(C)
    for i,l in np.ndindex(n,n):
        z = gaps[i,l]
        factor = np.exp(-.5*(m-1)*z)
        a[i,l] = F[i,l]*factor*geom(m,z)
        d[i,l] = C[i,l]*factor*geom(m,z)
        for k in range(n):
            x,y = gaps[i,k],gaps[k,l]
            pair = (sum(j*np.exp(j*y) for j in range(m)) if abs(x)<1e-13 else
                    (geom(m,x+y)-geom(m,y))/np.expm1(x))
            d[i,l] += 2*factor*pair*F[i,k]*F[k,l]
    return a,d


def trial(lam,A,H,rho,eps=.02,N=16):
    assert N == 16
    # Literal symmetric transfer, real multiplication marks at separation
    # t=N/2 and its folded translates. Work in the eigenbasis at t_source=0.
    n = len(lam)
    S = np.diag(np.sqrt(lam))
    K = S@S
    check(comm(A,H),0)
    F,C,Q,R,V,near = rotate(lam,A,rho)
    un = K,S@A@S,S@A@A@S
    rot = K,S@F@S,S@C@S
    j = S@H@S
    j1 = S@A@H@S
    j2 = S@A@A@H@S
    mark = j,j1,j2
    moved = j,j1+comm(Q,j),j2+2*comm(Q,j1)+comm(Q,comm(Q,j))+comm(R,j)
    T = (F+V)/2
    check(moved[1],S@(T@H+H@T.T)@S)
    # Full second-order combination, including the two marked half rows.
    P2 = np.diag(1/np.sqrt(lam))@(R+Q@Q)@S + (T-A/2)@A + A@A/4
    skew = (P2-P2.T)/2-(F@V+V@F)/4
    h1 = comm(V,H)/2
    h2 = comm(skew,H)+comm(V,comm(V,H))/4
    combined = (C@H+H@C)/2-comm(F,comm(F,H))/4+F@h1+h1@F+h2
    check(moved[2],S@combined@S)
    # Unsplit site derivative provides an independent cyclic trace.
    L = A/2
    site = K,L@K+K@L,L@L@K+2*L@K@L+K@L@L
    hm = H,0*H,0*H
    z = np.array([np.trace(x) for x in product([rot]*N,n)])
    check(z,[np.trace(x) for x in product([site]*N,n)])
    # Pressure sum after the far virtual excursions have been paired.
    prob = lam**N/z[0]
    pressure = N*(prob@np.diag(C)) - (N*(prob@np.diag(A)))**2
    omega = np.log(lam[:,None]/lam[None,:])
    for gap in range(1,N):
        pressure += 2*(N-gap)*np.sum(prob[:,None]*np.exp(-gap*omega)*F**2)
    check(pressure,z[2]/z[0]-(z[1]/z[0])**2)
    weights = []
    traces = []
    for shift in range(-2,3):
        m = N//2+2*shift
        seq = [moved]+[rot]*(m-1)+[moved]+[rot]*(N-m-1)
        old = [mark]+[un]*(m-1)+[mark]+[un]*(N-m-1)
        raw = [hm]+[site]*m+[hm]+[site]*(N-m)
        val = np.array([np.trace(x) for x in product(seq,n)])
        for alt in (old,raw):
            check(val,[np.trace(x) for x in product(alt,n)])
        traces.append(val)
        W = np.zeros_like(K)
        for r,row in enumerate(seq):
            if row is rot:
                W += S@product(seq[r+1:]+seq[:r],n)[0]@S
        weights.append(W)
    e = np.array([1.,-4,6,-4,1])
    d = np.array([0.,1,-2,1,0])
    ans = []
    weight = []
    for coeff in [e,d+e/4]:
        h = coeff@traces+eps*z
        assert h[0] > 0
        ans.append(h[2]/h[0]-(h[1]/h[0])**2)
        w = (np.einsum('i,ijk->jk',coeff,weights)+eps*N*np.diag(lam**N))/h[0]
        weight.append(near*(w+w.T)/2)
    W = weight[0]-weight[1]
    single = np.trace(W@C)
    check(single,np.trace(W@F@F)+np.trace(comm(A+F,W)@V)/2)
    # Numerical derivative formed directly from the varying unsplit transfer.
    def logratio(t):
        eig, axes = np.linalg.eigh(A)
        r = (axes*np.exp(t*eig/2))@axes.T
        u = r@K@r
        series = [np.linalg.matrix_power(u,i) for i in range(N+1)]
        vals = np.array([np.trace(H@series[k]@H@series[N-k]) for k in range(4,13,2)])
        reg = eps*np.trace(series[-1])
        return np.log((e@vals+reg)/((d+e/4)@vals+reg))
    step = .001
    f = [logratio(k*step) for k in [-2,-1,0,1,2]]
    check(ans[0]-ans[1],np.dot([-1,16,-30,16,-1],f)/(12*step**2),3e-5)
    return single,ans[0]-ans[1]


def tests():
    rng = np.random.default_rng(1589)
    signs = []
    for k in range(96):
        x = rng.uniform(.1,1.,size=(4,4))
        u = (1 if k<48 else .09)*x@x.T+np.diag(rng.uniform(.1,3.,size=4))
        lam,o = np.linalg.eigh(u)
        lam /= lam.max()
        A,H = [o.T@np.diag(rng.uniform(-1.,1.,size=4))@o for _ in range(2)]
        out = [trial(lam,A,H,r) for r in (1/16,.35)]
        check(out[0][1],out[1][1])
        signs.append(out[0][0])
        if k == 0:
            # An independent, source-dependent spectator cancels.
            a,b = np.linalg.eigh(np.array([[.9,.2],[.2,.6]]))
            a /= a.max()
            tilt = b.T@np.diag([.6,-.7])@b
            big = trial(np.kron(lam,a),np.kron(A,np.eye(2))+np.kron(np.eye(4),tilt),
                        np.kron(H,np.eye(2)),1/16)
            check(out[0][1],big[1])
    assert min(signs)<-.01 and max(signs)>.01
    print("PASS 96 positive periodic fixtures, two cuts, spectator, single blank range",
          min(signs),max(signs),flush=True)
    return signs


def time_sum():
    rng = np.random.default_rng(408)
    A = rng.normal(size=(5,5))
    A = (A+A.T)/2
    errors = []
    for rho in 2.**-np.arange(4,14):
        lam = np.exp(-rho*np.array([0.,0.,1.2,2.7,4.5]))
        F,C,*_ = rotate(lam,A,rho)
        S = np.diag(np.sqrt(lam))
        row = (S@S,S@F@S,S@C@S)
        for m in [0,1,2,11]:
            a,d = arc(lam,F,C,m)
            power = np.linalg.matrix_power(S,m)
            exact = product([row]*m,len(lam))
            check(power@a@power,exact[1])
            check(power@d@power,exact[2],2e-7)
        errors.append([rho,np.linalg.norm(a-m*F),np.linalg.norm(d-m*C-m*(m-1)*F@F)])
    assert errors[-1][1] < errors[0][1]/1e5
    assert errors[-1][2] < errors[0][2]/250
    print("PASS 40 repeated-level time sums, static errors",errors[-1],flush=True)
    return np.array(errors)


def variance():
    rng = np.random.default_rng(361)
    for _ in range(512):
        b = 2
        g = rng.uniform(1e-8,.6,size=10)
        dg = rng.normal(size=10)
        u = rng.normal(size=10)
        p = rng.dirichlet(np.ones(10))
        r = 4*np.tanh(b*g/2)**2
        r[-1],dg[-1] = 1,0
        R = p@r
        q = p*r/R
        v = 2*b*(1-r/4)*dg/np.sqrt(r)
        I = p@((u-p@u)**2)
        J = b*b*(p@((1-r/4)**2*dg**2))
        check(q@(v**2),4*J/R)
        var = q@((u+v-q@(u+v))**2)
        assert var <= (2*np.sqrt(I)+2*np.sqrt(J))**2/R+1e-12
        mask = r <= .6*R
        U = u-p@u
        exact = (q*(U+v)**2-p*U**2)[mask].sum()
        upper = (q*v**2)[mask].sum()/.4
        assert exact <= upper+1e-12
    d = sp.symbols("d",positive=True)
    x = sp.symbols("x",real=True)
    f = 4*(sp.chebyshevt(4,sp.cosh(d*x)/sp.sqrt(1-d*d))-1)/2
    leading = sp.simplify(sp.series(f,d,0,4).removeO()/d**2)
    assert sp.simplify(leading-16*(1+x*x)) == 0
    assert sp.diff(sp.log(leading),x,2).subs(x,2) == -sp.Rational(6,25)
    print("PASS 512 variance controls and avoided crossing",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--plot")
    args = parser.parse_args()
    symbolic()
    variance()
    signs = tests()
    data = time_sum()
    if args.plot:
        import matplotlib.pyplot as plt
        fig,ax = plt.subplots(1,2,figsize=(9,3.6),layout="constrained")
        ax[0].loglog(data[:,0],data[:,1],"o-",label="First derivative")
        ax[0].loglog(data[:,0],data[:,2],"o-",label="Second derivative")
        ax[0].set(xlabel="Energy bin width",ylabel="Absolute error",title="Static approximation on 11 rows")
        ax[0].legend()
        ax[1].bar(range(len(signs)),sorted(signs),color=["#b33c29" if s<0 else "#166691" for s in sorted(signs)])
        ax[1].set(xlabel="Sorted positive transfer fixtures",ylabel="Single blank contribution",title="Signed marked return")
        fig.savefig(args.plot,dpi=115)
