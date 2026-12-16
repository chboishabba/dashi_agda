"""TG132 HJ1–6 finite checks. See Docs/physics/YMClayP408CutHeatJets20261214.md.
Gauge channel thresholds after Polyanskiy et al., DOI 10.1109/TIT.2010.2043769.
"""
import itertools as it
import math
import numpy as np
import sympy as sp
from scipy.special import roots_chebyu


def jets():
    v = sp.Symbol("v")
    for k in range(1, 10):
        # Exact formal normalized derivative through order k.
        p = [sp.Rational((-1)**j*(j+2), math.factorial(j)) for j in range(k+1)]
        h = [sp.Rational(2**j-3, math.factorial(j)) for j in range(k+1)]
        a = sum(x*v**j for j,x in enumerate(p))
        b = sum(x*v**j for j,x in enumerate(h))
        coeff = sp.series(b*b/a,v,0,k+1).removeO().coeff(v,k)
        inv = [1/p[0]]
        for j in range(1,k+1):
            inv.append(-sum(p[i]*inv[j-i] for i in range(1,j+1))/p[0])
        assert coeff == sum(h[i]*h[j]*inv[k-i-j] for i in range(k+1)
                            for j in range(k+1-i))
    print("9 exact normalized jets PASS", flush=True)


def finite():
    # Heat on Z2 links of a ring coupled to a hidden binary mark. Each
    # occurrence touches two adjacent bonds, including the periodic seam.
    n = 5
    states = np.array(list(it.product([-1,1],repeat=n)))
    w = np.array([np.prod(4+u*states*np.roll(states,1,axis=1),axis=1)
                  for u in (-1,1)], dtype=np.int64)
    def diff(x,e):
        return x[:,np.arange(2**n)^(1<<e)]-x
    count = 0
    for form in [(1,1),(2,1),(1,1,1),(2,2)]:
        for indices in it.product(range(n), repeat=sum(form)):
            if not any(all(i==j or (x-y)%n not in (0,1,n-1)
                           for j,y in enumerate(indices)) for i,x in enumerate(indices)):
                continue
            numer = np.ones_like(w)
            i = 0
            for length in form:
                a = w
                for e in indices[i:i+length]:
                    a = diff(a,e)
                numer *= a
                i += length
            assert all(sum(sp.Rational(int(x),int(y)**(len(form)-1))
                           for x,y in zip(row,base)) == 0 for row,base in zip(numer,w))
            count += 1
    assert count > 100
    # Weighted first and second quotient jets compared to heat diagonalization.
    rng = np.random.default_rng(132)
    base = w/w.sum()
    for _ in range(32):
        weights = rng.uniform(size=n)
        def gen(a):
            return sum(r*diff(a,e) for e,r in enumerate(weights))
        def smooth(a,t):
            for e,r in enumerate(weights):
                a = a + (-np.expm1(-2*r*t)/2)*diff(a,e)
            return a
        t = rng.uniform(.05,.8)
        p,h = [],[]
        a = base
        for j in range(3):
            heat = smooth(a,t)
            p.append(heat.sum(axis=0))
            h.append(heat[1]-heat[0])
            np.testing.assert_allclose(heat,
                [smooth(base,t),gen(smooth(base,t)),gen(gen(smooth(base,t)))][j],atol=1e-14)
            a = gen(a)
        f = h[0]/p[0]
        first = (2*f*h[1]-f*f*p[1]).sum()
        second = (2*f*h[2]-f*f*p[2]+2*(h[1]-f*p[1])**2/p[0]).sum()
        def norm(u):
            law = smooth(base,u)
            return ((law[1]-law[0])**2/law.sum(axis=0)).sum()
        eps = 1e-4
        np.testing.assert_allclose(first,(norm(t+eps)-norm(t-eps))/(2*eps),atol=1e-7)
        np.testing.assert_allclose(second,(norm(t+eps)+norm(t-eps)-2*norm(t))/eps**2,atol=1e-6)
        assert first <= 1e-14
    print(count,"isolated terms and 32 weighted channels PASS",flush=True)


def code():
    # SU(2) Haar semicircle. I and its speed from independent quadrature orders.
    def moments(size):
        x,w = roots_chebyu(size)
        w *= 2/np.pi
        c = .65
        l = np.log1p(c*x)
        return np.array([w@((1+c*x)*l), -12*c*(w@(x*l))])
    info, speed = moments(96)
    np.testing.assert_allclose(moments(48),[info,speed],atol=1e-13)
    assert info>0 and speed<0
    for k in (2,4,6,8,10):
        for p in (np.arange(1,k+1,dtype=float),np.ones(k),np.eye(k)[0]):
            p = p/p.sum()
            sq = [ (2*p[list(s)].sum()-1)**2 for s in it.combinations(range(k),k//2)]
            np.testing.assert_allclose(np.mean(sq),(k*(p@p)-1)/(k-1),atol=1e-14)
            assert np.mean(sq) <= max(p)+1e-14
    print("balanced mark and SU(2) threshold PASS", info,speed,flush=True)


def suffix():
    # Two angular observations. The first is heated, the second revealed.
    x,y = np.meshgrid(*([np.arange(128)*2*np.pi/128]*2),indexing="ij")
    mixed = []
    for t in [.01,.2,1.]:
        for c in [-.45,.45]:
            for a in [-.25,.25]:
                def law(u):
                    p = 1+c*np.exp(-u)*np.cos(x-y)
                    h = .25*np.exp(-u)*np.cos(x)+a*np.cos(y)
                    return p,h/p,h.mean(axis=1,keepdims=True)
                def innovation(u):
                    p,f,m = law(u)
                    return (p*(f-m)**2).mean()
                p,f,m = law(t)
                score = -c*np.exp(-t)*np.sin(x-y)/p
                dm = -.25*np.exp(-t)*np.sin(x)
                dg = dm/p-f*score-dm
                cross = (p*(f-m)*dm*score).mean()
                mixed.append(cross)
                eps = 1e-5
                np.testing.assert_allclose((innovation(t+eps)-innovation(t-eps))/(2*eps),
                    -2*(p*dg**2).mean()+4*cross, atol=1e-10)
    assert min(mixed)<0<max(mixed)
    print("12 moving-prefix trials PASS, mixed range",min(mixed),max(mixed),flush=True)


if __name__ == "__main__":
    jets()
    finite()
    code()
    suffix()
