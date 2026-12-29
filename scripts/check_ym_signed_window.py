"""CSK11–14 controls. Johl Brown / DASHI, ChatGPT-assisted."""
import numpy as np
import sympy as sp
from scipy.linalg import expm
from scipy.special import logsumexp
from scipy.integrate import quad


def exact():
    a,b,d = sp.symbols("a b d", positive=True)
    E,M = a+b-2*d,(a+b+2*d)/4
    c = (a-b)/(2*M)
    assert sp.cancel(M*E-M**2*c**2-a*b+d**2) == 0
    r,R,q,l,z,y,k,h,p,u,t,m = sp.symbols("r R q l z y k h p u t m")
    c = sp.Symbol("c")
    lhs = y*k-R*z*h
    rhs = (y-c*z)*k+c*z*(k-c*h)+(c**2-R)*z*h
    assert sp.expand(lhs-rhs)==0
    e,p,t = y-c*z,k-c*h,l-c*u
    total = 2*(k*k-R*h*h+l*y-R*u*z)+8*m*(k*y-R*h*z)
    split = (2*p*p+2*t*e+8*m*p*e+2*c*(2*p*h+t*z+u*e+4*m*(p*z+h*e))
             +(c*c-R)*(2*h*h+2*u*z+8*m*h*z))
    assert sp.expand(total-split)==0
    eps,mp,rp = sp.symbols("eps mp rp")
    assert sp.cancel(((mp*r+M*rp)*(M+eps)-(M*r+eps)*mp)/(M+eps)**2
                     -M*rp/(M+eps)-(r-1)*eps*mp/(M+eps)**2)==0
    print("PASS signed Gram determinant, mixed jets and regulator",flush=True)


def window():
    rng = np.random.default_rng(1589)
    graph = []
    for j in (64,128,256,512,1024,2048):
        for case in range(12):
            x = rng.uniform(.001,.6,18)
            J = case%3
            logs = np.log(rng.uniform(.2,1,18))
            if case==0:
                x[:] = .08
            def vec(n):
                return np.r_[logs-n*x,logs-(2*j+J-n)*x]
            f = logsumexp(np.array([vec(i) for i in range(j+1)]),axis=1)
            B = 6*(np.log(2)+logsumexp(logs)-f[j])/j
            slopes = np.diff(f,prepend=f[0])
            for w in (1,2,int(j**(1/3))):
                ids = np.arange(j//2,3*j//4+1)
                n = ids[np.argmin(slopes[ids+w]-slopes[ids-w])]
                s = slopes[n]
                d = 10*w*B/j
                assert -B-1e-12<=s<=1e-12 and slopes[n+w]-slopes[n-w]<=d+1e-12
                freq = np.r_[-x,x]
                v = np.exp((vec(n)-f[n])/2)
                assert sum((v*(freq-s))**2)<=2*np.expm1(w*d)/w**2+1e-11
                for t in range(-w,w+1):
                    assert sum((v*np.expm1(t*(freq-s)/2))**2)<=2*np.expm1(w*d)+1e-11
                U,V = v*np.exp(-freq/2),v*np.exp(freq/2)
                Y,Z = U-V,(U+V)/2
                M = Z@Z
                c,r = Y@Z/M,Y@Y/M
                T = (np.outer(Y,Y)-r*np.outer(Z,Z))/M
                norm = sum(abs(np.linalg.eigvalsh(T)))
                np.testing.assert_allclose(norm**2,4*r*(r-c*c),atol=1e-12)
                assert norm<=2*np.sqrt(r*np.expm1(d))+1e-11
                if w==2:
                    assert sum((Z*(freq-s))**2)/M<=2*np.exp(B)*np.expm1(2*d)+1e-11
        # Symmetric pair at the center versus an earlier placement.
        for n in (j,j//2):
            v = np.exp(-.04*(np.array([n,2*j-n])-n))
            Y,Z = v*np.array([1,-1]),v
            ratio = np.linalg.norm(np.outer(Y,Y)-np.outer(Z,Z),ord="nuc")/(Z@Z)
            if n==j:
                assert abs(ratio-2)<1e-12
            else:
                graph.append((j,ratio))
    print("PASS 216 signed windows and symmetric countercontrols",flush=True)
    return np.array(graph)


def derivative():
    rng = np.random.default_rng(369)
    mu = quad(lambda v: np.pi*v/np.cosh(np.pi*v)**2,0,50)[0]
    for case in range(32):
        b = 2+2*(case%3)
        O = np.diag(rng.uniform(-1,1,4))
        H = np.diag(rng.normal(size=4))
        K = .93*np.eye(4)+.07*np.ones((4,4))/4
        if case%2:
            K += np.diag(rng.uniform(0,.12,4))
        lam,Q = np.linalg.eigh(K)
        S = (Q*np.sqrt(lam))@Q.T
        def evaluate(t):
            D = expm(t*O/2)
            T = S@D@D@S
            mark = S@D@(H+t*O)@D@S
            def place(i):
                return np.linalg.matrix_power(T,9+i)@mark@np.linalg.matrix_power(T,23+2*b-i)
            a,h,c = [place(i) for i in (0,b,2*b)]
            Z = (a-c)/2
            return Z/np.linalg.norm(Z),np.linalg.norm(a-2*h+c)**2/np.linalg.norm(Z)**2
        P,r = evaluate(0)
        h = 1e-5
        (left,l),(right,u) = evaluate(-h),evaluate(h)
        x = b*np.log(lam[:,None]/lam[None,:])
        weights = (Q.T@P@Q)**2
        s = np.sum(weights*x)
        sigma = np.sqrt(np.sum(weights*(x-s)**2))
        fp = 4*np.tanh(s/2)/np.cosh(s/2)**2
        np.testing.assert_allclose(r,np.sum(weights*4*np.tanh(x/2)**2),atol=1e-11)
        lead = b*fp*np.sum(P*(O@P-P@O))
        cap = 8*sigma*np.linalg.norm(right-left)/(2*h)+4*sigma*(b+abs(fp)*mu)
        assert abs((u-l)/(2*h)-lead)<=cap+1e-7
    print("PASS 32 split moving-mark derivatives including degeneracies",flush=True)


if __name__=="__main__":
    import sys
    exact()
    graph = window()
    derivative()
    if len(sys.argv)>1:
        import matplotlib.pyplot as plt
        fig,ax = plt.subplots(figsize=(5,3),layout="constrained")
        ax.semilogy(graph[:,0],graph[:,1],"o-",label="Earlier placement")
        ax.axhline(2,color="maroon",label="Symmetric center")
        ax.set(xlabel="Late index j",ylabel="Signed trace norm / ratio")
        ax.legend()
        fig.savefig(sys.argv[1])
