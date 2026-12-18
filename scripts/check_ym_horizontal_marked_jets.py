"""Exact square-free source jets under Gaussian horizontal translation.
Finite rational comparators only; no continuous nonlinear Wilson integration.
"""
import json
from functools import lru_cache
from itertools import product
from math import factorial
import sympy as s

x=s.Symbol('x')
t,u,e,a,b=s.symbols('t u e a b')
labels=(t,u,e,a,b)
N=1<<len(labels)


def coefficients(poly):
    out={}
    for powers,c in s.Poly(s.expand(poly),*labels).terms():
        if max(powers)<=1:
            out[sum(v<<i for i,v in enumerate(powers))]=s.expand(c)
    return out


def subsets(mask):
    sub=mask
    while sub:
        yield sub
        sub=(sub-1)&mask


def exp_jet(L):
    assert L.get(0,0)==0
    E={0:s.S.One}
    for mask in range(1,N):
        bit=mask&-mask
        E[mask]=s.expand(sum(L.get(sub,0)*E[mask^sub] for sub in subsets(mask) if sub&bit))
    return E


def log_jet(Z):
    assert Z[0]==1
    L={0:s.S.Zero}
    for mask in range(1,N):
        bit=mask&-mask
        L[mask]=s.expand(Z[mask]-sum(L[sub]*Z[mask^sub] for sub in subsets(mask) if sub!=mask and sub&bit))
    return L


def run():
    checks=0
    for h,c,d,q in [(2,1,3,1),(3,-2,4,-1),(5,3,4,2),(4,-3,5,0)]:
        H=s.Rational(h); C=s.Rational(c); D=s.Rational(d)
        K=D-C*C/H
        assert K>0; checks+=1
        # Centered relative x, retained q; v=x-C*q/H.
        v=x-C*q/H
        def action(v,q): return (H*v*v+2*C*v*q+D*q*q)/2
        Q=q+t+2*u
        S0=action(v,q)
        @lru_cache(None)
        def moment(n):
            return s.S.One if n==0 else (s.S.Zero if n%2 else (n-1)*moment(n-2)/H)
        def integrate(poly):
            return s.expand(sum(c*moment(p[0]) for p,c in s.Poly(poly,x).terms()))
        outputs=[]
        for V in [v,v-C*(t+2*u)/H]:
            # Independent perturbation label e and two distinct marked labels.
            perturb=V**3+V*Q**2+Q**4
            F=(V+Q)**2/2
            G=V**2-Q*V+Q**2
            L=coefficients(-action(V,Q)+S0-e*perturb+a*F+b*G)
            raw=exp_jet(L)
            Z={m:integrate(p) for m,p in raw.items()}
            log=log_jet(Z)
            reconstructed=exp_jet(log)
            for mask in range(N):
                assert reconstructed[mask]==Z[mask]; checks+=1
            outputs.append((Z,log,L))
        for i in (0,1):
            for mask in range(N):
                assert outputs[0][i][mask]==outputs[1][i][mask]; checks+=1
        L=outputs[1][2]
        assert L.get(1,0)==-K*q and L.get(2,0)==-2*K*q and L.get(3,0)==-2*K; checks+=3
        # Exact first moment and connected two-mark derivative at e=0.
        log=outputs[1][1]
        assert log[8]==integrate((v+q)**2/2); checks+=1
        f=(v+q)**2/2; z=v*v-q*v+q*q
        assert log[24]==integrate(f*z)-integrate(f)*integrate(z); checks+=1
    # Every block with k action derivatives costs at least ceil(k/2)
    # after centering, and a mark with l derivatives costs (l-2)_+.
    # Exhaustive ordered size lists, not a probabilistic estimate.
    @lru_cache(None)
    def action_min(n):
        if n==0:return 0
        return min(max(1,k-1)+action_min(n-k) for k in range(1,n+1))
    for n in range(33):
        assert action_min(n)==(n+1)//2; checks+=1
        for m in range(1,5):
            for l in product(range(n+1),repeat=m):
                if sum(l)>n:continue
                power=sum(max(0,k-2) for k in l)+action_min(n-sum(l))
                assert power>=max(0,(n-2*m+1)//2); checks+=1
    return {'checks':checks,'status':'PASS','scope':'finite rational Gaussian square-free source jets, two joint marks, Schur translation and power count'}

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
