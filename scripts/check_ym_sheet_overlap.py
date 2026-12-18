"""TG99 finite controls. No sampling of the Wilson measure."""
from itertools import product
from math import isqrt
from random import Random
import sympy as sp
from check_ym_signed_replica_currents import F, I, mul, inv, prod

def main():
    n=0
    for k in range(3,53):
        c,s=F(k*k-1,k*k+1),F(2*k,k*k+1)
        q=c,s,F(0),F(0)
        beta=4/s**2
        pair=[inv(q),q]
        for i,j in product(range(2),repeat=2):
            tr=sum(mul(pair[u],inv(pair[v]))[0] for u,v in [(i,j),(1-i,1-j)])
            assert beta*tr==2*beta*c*c+8*(2*i-1)*(2*j-1)
            n+=1
        for sign in [-1,0,1]:
            y=[inv(q),I,q][sign+1]
            assert beta*(mul(q,inv(y))[0]-mul(inv(q),inv(y))[0])==8*sign
            n+=1
    print(n,'sheet checks PASS',flush=True)
    rng=Random(991)
    def unit():
        x=[F(rng.randint(-9,9),10) for _ in range(3)]
        r=sum(t*t for t in x)
        return ((1-r)/(1+r),*(2*t/(1+r) for t in x))
    for _ in range(30):
        u,v,x,y=[unit() for _ in range(4)]
        a,b=[unit() for _ in range(2)]
        for mask in range(1,16,2):
            if mask&2:
                continue
            def action(i,j,m):
                h=[[i,j,x,y],[u,v,a,b]]
                return sum(prod([h[r^((m>>l)&1)][l] for l in range(4)])[0] for r in (0,1))
            def diff(i,j):
                return action(i,j,0)-action(i,j,mask)
            z,w=unit(),unit()
            assert diff(z,w)-diff(u,w)-diff(z,v)+diff(u,v)==prod([
                tuple(t-r for t,r in zip(z,u)),tuple(t-r for t,r in zip(w,v)),x,y])[0]
            n+=1
    # Exhaust exact 3x3 torus, compare spin and domain wall sums.
    edges=[(3*i+j,k) for i,j in product(range(3),repeat=2)
           for k in (3*((i+1)%3)+j,3*i+(j+1)%3)]
    walls={}
    for x in product([-1,1],repeat=9):
        cut=tuple(t for t,(i,j) in enumerate(edges) if x[i]!=x[j])
        walls.setdefault(cut,[]).append(x[0]*x[4])
    assert len(walls)==256
    for cut,signs in walls.items():
        assert len(signs)==2 and signs[0]==signs[1]
        n+=1
    for r in [2,3,5,10,100,10000]:
        z=sum(F(1,r**len(cut)) for cut in walls)
        corr=sum(F(sgn[0],r**len(cut)) for cut,sgn in walls.items())/z
        assert 0<corr<1 and (r<100 or corr>F(99,100))
        n+=1
    # Mixed derivative sublevel, with arbitrary row and column nuisance terms.
    for k in [8,16,32]:
        for _ in range(20):
            a,b=[[rng.randrange(-k,k) for _ in range(k)] for _ in range(2)]
            hit=[[(i*j+a[i]+b[j])%99991==0 for j in range(k)] for i in range(k)]
            rect=sum(sum(x and y for x,y in zip(p,q))**2 for p,q in product(hit,repeat=2))
            assert sum(map(sum,hit))**4<=rect*k**4 and rect<=2*k**3
            n+=1
    p,q=sp.symbols('p q',positive=True)
    # Arbitrary correlated sign priors, binary channels with affinity 3/5.
    for k in range(1,6):
        for trial in range(10):
            prior=[rng.randint(1,100) for _ in range(2**k)]
            mass=sum(prior)
            err=F(0)
            for y in range(2**k):
                w=[p*9**(k-(z^y).bit_count()) for z,p in enumerate(prior)]
                t=sum(w)
                err+=F(t*t-sum(x*x for x in w),t*mass*10**k)
            assert err<=((1+F(3,5))**k-1)/2
            n+=1
    x,y=sp.symbols('x y')
    # Unnormalised cosets, actual nonuniform incident weights and signed marks.
    for _ in range(100):
        w=[rng.randint(1,100)**2 for _ in range(64)]
        f=[rng.choice([-1,1]) for _ in w]
        g=[0,7,56,63]
        loss=F(0)
        for i,u in enumerate(w):
            m=F(sum(w[i^j]*f[i^j] for j in g),sum(w[i^j] for j in g))
            loss+=u*(f[i]-m)**2
        bound=sum(isqrt(w[i]*w[i^j]) for i in range(64) for j in g[1:])
        assert loss<=bound
        n+=1
    assert sp.expand(x*y*(x*x+y*y)-2*x*x*y*y-x*y*(x-y)**2)==0
    n+=1
    assert sp.simplify((sp.sqrt(p)-sp.sqrt(q))**2-(p+q-2*sp.sqrt(p*q)))==0
    print(n+1,'total checks PASS')
if __name__=='__main__':
    main()
