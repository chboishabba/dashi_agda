"""TG113: exact finite switch, generated Hessian and weighted row controls.
Synthetic positive spin kernels and original lattice incidence only; not Wilson integration.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random


def run():
    checks = 0
    rng = Random(113)
    # two adjacent selected columns; all spatial interactions internal to
    # the block, exterior site fields and both periodic temporal arcs retained.
    M = 6
    states = list(product((-1, 1), repeat=2*M))
    def at(x,c,t): return x[c*M+t%M]
    def wt(x,h):
        power = sum(at(x,c,t)*at(x,c,t+1) for c in range(2) for t in range(M))
        power += sum(at(x,0,t)*at(x,1,t) for t in range(M))
        power += sum(h[c*M+t]*at(x,c,t) for c in range(2) for t in range(M))
        return Q(2)**power
    def swap(x,y,S):
        return (tuple(y[i] if i%M in S else x[i] for i in range(2*M)),
                tuple(x[i] if i%M in S else y[i] for i in range(2*M)))
    cuts = ({0}, {5,0,1})
    for _ in range(160):
        x,y = rng.choice(states),rng.choice(states)
        h = tuple(rng.choice((-1,0,1)) for _ in range(2*M))
        weights=[]; signed=[]; amplitudes=[]
        for b in product((0,1),repeat=2):
            u,v=x,y
            for i in range(2):
                if b[i]: u,v=swap(u,v,cuts[i])
            weights.append(wt(u,h)*wt(v,h))
            f=(at(u,0,0)+2*at(u,1,0))-(at(v,0,0)+2*at(v,1,0))
            g=(at(u,0,3)*at(u,1,3))-(at(v,0,3)*at(v,1,3))
            signed.append(f*g); amplitudes.append(abs(f*g))
        a,b,c,d=weights
        assert a*d==b*c; checks+=1
        assert signed==[signed[0],-signed[0],-signed[0],signed[0]]; checks+=1
        assert len(set(amplitudes))==1; checks+=1
        lhs=sum(w*s for w,s in zip(weights,signed))/sum(weights)
        rhs=signed[0]*(a-b)/(a+b)*(a-c)/(a+c)
        assert lhs==rhs; checks+=1
        assert abs(lhs)==amplitudes[0]*abs((a-b)/(a+b))*abs((a-c)/(a+c)); checks+=1
    # Actual finite normalized generated partition derivative: use formal
    # exp(-t A-s B-ts H), truncated to degree (1,1).  Verify that the
    # mixed derivative of -log Z is E H - Cov(A,B), including signed data.
    for trial in range(6):
        h=tuple(rng.choice((-1,0,1)) for _ in range(2*M))
        z=za=zb=zab=eh=Q(0)
        for x in states:
            w=wt(x,h)
            A=at(x,0,0)+2*at(x,1,0)
            B=at(x,0,3)*at(x,1,3)-at(x,0,3)
            H=at(x,0,0)*at(x,1,0) if trial%2 else 0
            z+=w; za-=w*A; zb-=w*B; zab+=w*(A*B-H); eh+=w*H
        deriv=-(z*zab-za*zb)/z**2
        cov=(zab+eh)/z-za*zb/z**2
        assert deriv==eh/z-cov; checks+=1
    # Literal plaquette incidence, time/space cylinder: choose separated
    # columns of one direction or coupled adjacent pairs with omitted roots.
    for N in (4,5,6):
        L=(M,N,N,N)
        sites=list(product(*(range(l) for l in L)))
        def step(x,i): return tuple((v+1)%L[k] if k==i else v for k,v in enumerate(x))
        def col(e): return e[0][1:]
        blocks=[{(0,1,1),(0,2,1)}, {(2,1,1),(2,2,1)}]
        owner={e:i for i,B in enumerate(blocks) for e in B}
        incidence={}
        for x in sites:
            for mu,nu in combinations(range(4),2):
                es=((x,mu),(step(x,mu),nu),(step(x,nu),mu),(x,nu))
                active=[e for e in es if e[1]==1 and col(e) in owner]
                if not active: continue
                ids={owner[col(e)] for e in active}
                assert len(ids)==1; checks+=1
                if mu==0:
                    assert len(active)==2 and col(active[0])==col(active[1]); checks+=1
                else:
                    assert len({e[0][0] for e in active})==1; checks+=1
                for e in es:
                    if e not in active: incidence.setdefault(e,set()).update(ids)
        assert all(len(v)<=2 for v in incidence.values()); checks+=1
    # Exact Schur row bound for weighted temporal kernels with finite spatial degree.
    for n in (3,4,6,8):
        for r in (Q(1,4),Q(1,2),Q(3,4)):
            for d in range(n):
                A=[[r**min(abs(i-j),n-abs(i-j)) if min(abs(i-j),n-abs(i-j))>=d else Q(0) for j in range(n)] for i in range(n)]
                cap=(1 if d==0 else 0)+2*r**max(1,d)/(1-r)
                assert all(sum(row)<=cap for row in A); checks+=n
                for _ in range(20):
                    u=[rng.randrange(-3,4) for _ in range(n)]; v=[rng.randrange(-3,4) for _ in range(n)]
                    z=sum(u[i]*A[i][j]*v[j] for i,j in product(range(n),repeat=2))
                    assert z*z<=cap*cap*sum(x*x for x in u)*sum(y*y for y in v); checks+=1
    print('PASS exact rational/integer assertions',checks)

if __name__=='__main__': run()
