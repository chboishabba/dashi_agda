"""JMD/DASHI: finite late-history candidates and exact local guard certificates.
Classical Koenigs, differential radical invariants and polynomial ideals retain credit.
No claim of general exact global event isolation.
"""
import sympy as S
from itertools import product
Q=S.Rational
ZERO=(Q(0),Q(0)); ONE=(Q(1),Q(0)); OMEGA=(Q(0),Q(1))

def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(x,r):return tuple(a*r for a in x)
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d

def conj(x):return x[0]-x[1],-x[1]
def norm(x):return x[0]**2-x[0]*x[1]+x[1]**2
def power(x,k):
    p=ONE
    for _ in range(k):p=mul(p,x)
    return p

def poly_mul(x,y,N):
    z=[ZERO]*(N+1)
    for j,a in enumerate(x):
        for k,b in enumerate(y[:N+1-j]):z[j+k]=add(z[j+k],mul(a,b))
    return z

def inverse_coeff(drivers,N):
    assert all(norm(z)==1 and b>0 for z,b in drivers)
    B=sum(b for _,b in drivers); alpha=-B
    q=[None]+[scale(sum_e(scale(power(conj(z),k),b) for z,b in drivers),-2) for k in range(1,N)]
    g=[ZERO,ONE]+[ZERO]*(N-1)
    for n in range(2,N+1):
        p=g[:n]+[ZERO]; out=ZERO
        for k in range(1,n):
            p=poly_mul(p,g,n)
            out=add(out,mul(q[k],p[n]))
        g[n]=scale(out,1/(alpha*(n-1)))
    # Independent truncated equation alpha*w*g'=q(g)*g.
    p=g; rhs=[scale(c,alpha) for c in g]
    for k in range(1,N):
        p=poly_mul(p,g,N)
        rhs=[add(a,mul(q[k],b)) for a,b in zip(rhs,p)]
    assert rhs==[scale(c,alpha*k) for k,c in enumerate(g)]
    return g

def sum_e(xs):
    z=ZERO
    for x in xs:z=add(z,x)
    return z

def row(z,j,side):
    a,b=mul(power(OMEGA,(-j)%3),z)
    return a-b if side==1 else a

def germ(g,w,j,side):return [S.expand(row(mul(c,power(w,k)),j,side)) for k,c in enumerate(g)][1:]

def candidates(g,obs,j):
    """Return finite algebraic chart candidates before late chamber/global guards.
    Exact rational Taylor input only (algebraic output roots). Refuse zero germ.
    """
    if all(v==0 for v in obs):return None
    t=S.Symbol('t'); out=set()
    for side in (0,1):
        w=mul(power(OMEGA,j),(obs[0]+side*t,t))
        pols=[S.Poly(a-b,t,domain='QQ') for a,b in zip(germ(g,w,j,side),obs)]
        nonzero=[p for p in pols if not p.is_zero]
        assert nonzero, 'unpaid finite-candidate bound'
        p=nonzero[0]
        for q in nonzero[1:]:p=S.gcd(p,q)
        if p.degree()>0:
            for root in p.real_roots():
                out.add(tuple(S.simplify(x.subs(t,root)) if hasattr(x,'subs') else x for x in w))
    return out

# Local polynomial time reparametrisation in actual Eisenstein coordinates.
X,Y=S.symbols('x y'); vars=(X,Y)
def field(drivers,z):
    D=Q(1); N=ZERO
    for site,b in drivers:
        a=add(ONE,mul(z,conj(site))); d=add(ONE,scale(mul(z,conj(site)),-1))
        den=norm(d); num=scale(mul(a,conj(d)),-b)
        N=add(scale(N,den),scale(num,D)); D*=den
    return tuple(S.expand(v) for v in mul(z,N)),S.expand(D)

def local_sign(p,F,vs,pt,budget=8):
    """First nonzero Lie derivative, or ideal-certified zero; otherwise unknown.
    Positive denominator time scaling preserves forward/backward sign.
    """
    L=[]; p=S.expand(p)
    for k in range(budget+1):
        val=p.subs(dict(zip(vs,pt)))
        if val!=0:return ('sign',int(S.sign(val)),k)
        if p==0:return ('zero',k)
        if L and S.groebner(L,*vs,domain='QQ').reduce(p)[1]==0:return ('zero',k)
        L.append(p)
        p=S.expand(sum(S.diff(p,v)*f for v,f in zip(vs,F)))
    return ('unknown',budget)


def lie(p,F,vs):return S.expand(sum(S.diff(p,v)*f for v,f in zip(vs,F)))

def local_row(drivers,pt):
    F,D=field(drivers,(X,Y))
    def compare(a,b):
        s=local_sign(a-b,F,vars,pt)
        if s[0]=='unknown':raise ValueError('guard budget exhausted')
        return 0 if s[0]=='zero' else s[1]
    def maximum(a,b):return a if compare(a,b)>=0 else b
    top=maximum(X,Y)
    return top-maximum(Y,Q(0)),top-maximum(X,Q(0))

def local_pair(drivers,left,right,invariant=()):
    U,V=S.symbols('u v'); vs=(X,Y,U,V); pt=left+right
    F,D=field(drivers,(X,Y)); G,E=field(drivers,(U,V))
    joint=tuple(S.expand(f*E) for f in F)+tuple(S.expand(g*D) for g in G)
    basis=S.groebner(invariant,*vs,domain='QQ') if invariant else None
    if basis:
        assert all(p.subs(dict(zip(vs,pt)))==0 for p in invariant)
        assert all(basis.reduce(lie(p,joint,vs))[1]==0 for p in invariant)
    try: rows=local_row(drivers,left); other=local_row(drivers,right)
    except ValueError: return [('unknown',0),('unknown',0)]
    out=[]
    for a,b in zip(rows,other):
        p=S.expand(a-b.subs({X:U,Y:V},simultaneous=True))
        if basis and basis.reduce(p)[1]==0:out.append(('zero',0))
        else:out.append(local_sign(p,joint,vs,pt,budget=4))
    return out


def late_guard(g,w,ell):
    """Certified sign on all 0<r<=cap, from universal inverse Cauchy bound.
    g contains the actual first 2n coefficients; ell is one of the three
    chamber walls (a,b,a-b). Zero is an invariant ray by the finite guard lemma.
    """
    M=sum(abs(x) for x in w); R=Q(1,64)
    if not M:return (0,Q(1),0)
    cs=[S.expand(ell(mul(c,power(w,k)))) for k,c in enumerate(g)][1:]
    for k,c in enumerate(cs,1):
        if c:
            cap=min(Q(1),R/(2*M),3*abs(c)*R**k/(32*M**(k+1)))
            return int(S.sign(c)),cap,k
    return 0,Q(1),0


def main():
    families=[[(ONE,Q(1))],[(ONE,Q(1)),(OMEGA,Q(2))],[(ONE,Q(1)),(OMEGA,Q(1)),(power(OMEGA,2),Q(1))],[(ONE,Q(1)),(OMEGA,Q(2)),(power(OMEGA,2),Q(3))],[(ONE,Q(1)),((Q(8,7),Q(3,7)),Q(2))]]
    # Last site (8/7,3/7) has norm 1.
    total=0; maxc=0; tails=0
    for drivers in families:
        n=len(drivers); g=inverse_coeff(drivers,2*n)
        assert any(c!=ZERO for c in g[2:n+2])
        for j,side,(a,b) in product(range(3),(0,1),[(Q(1,8),Q(1,32)),(Q(1,8),Q(0)),(Q(1,8),Q(-1,32))]):
            w=mul(power(OMEGA,j),(a,abs(b) if side else -abs(b)))
            obs=germ(g,w,j,side)
            out=candidates(g,obs,j)
            assert out is not None and w in out
            assert len(out)<=4*n
            total+=1;maxc=max(maxc,len(out))
            for ell in (lambda x:x[0],lambda x:x[1],lambda x:x[0]-x[1]):
                sg,cap,k=late_guard(g,w,ell); assert cap>0
                if sg:
                    # Dominance certified for every later r, independent of sample.
                    M=sum(abs(x) for x in w);R=Q(1,64);u=cap*M/R
                    c=ell(mul(g[k],power(w,k)))
                    tail=Q(8,3)*R*u**(k+1)/(1-u)
                    assert u<=Q(1,2) and tail<=abs(c)*cap**k/2
                tails+=1
        # Kernel-line controls. If a finite prefix is zero, all angular
        # moments through degree 2n-1 vanish, so the corresponding ray is invariant.
        for j,side in product(range(3),(0,1)):
            eta=mul(power(OMEGA,j),(Q(side),Q(1)))
            w=scale(eta,Q(1,8)); obs=germ(g,w,j,side)
            c=[mul(eta,conj(z)) for z,b in drivers]
            angular=[sum(b*power(v,k)[1] for v,(_,b) in zip(c,drivers)) for k in range(1,2*n)]
            assert all(v==0 for v in obs)==all(v==0 for v in angular)
            if any(obs):assert w in candidates(g,obs,j)
            total+=1
    print('PASS',total,'finite-germ candidate controls; maximum candidate count in visible fixtures',maxc,flush=True)
    print('PASS',tails,'uniform late chamber guard bounds',flush=True)
    # Reflection invariant real ray; transverse ray crossings; exact boundary tangency.
    F,D=field(families[0],(X,Y)); assert local_sign(Y,F,vars,(Q(1,4),0))[0]=='zero'
    assert local_sign(X-Y,F,vars,(Q(1,4),Q(1,4)))[0]=='sign'
    # Construct a two-driver tangency on the positive real ray at r=1/4.
    site1=OMEGA;site2=conj((Q(8,7),Q(3,7)))
    r=Q(1,4)
    def ang(z):
        c=conj(z);return c[1]/norm(add(ONE,scale(c,-r)))
    weight=-ang(site1)/ang(site2);assert weight>0
    F,D=field([(site1,Q(1)),(site2,weight)],(X,Y))
    assert F[1].subs({X:r,Y:0})==0
    tangent=local_sign(Y,F,vars,(r,0));assert tangent[0]=='sign' and tangent[2]==2
    reverse=local_sign(Y,tuple(-f for f in F),vars,(r,0));assert tangent==reverse
    print('PASS invariant, transverse and order-two tangency guard controls',tangent,flush=True)
    U,V=S.symbols('u v'); drivers=[(ONE,Q(1))]
    a=(Q(1,4),Q(1,8)); b=conj(a)
    refl=(U-X+Y,V+Y)
    assert all(q[0]=='zero' for q in local_pair(drivers,a,b,refl))
    assert any(q[0]=='sign' for q in local_pair(drivers,(Q(1,4),0),(Q(1,4),Q(-1,8))))
    # A reflected pair has identical initial analytic observations but diverges
    # globally after crossing the visible sector for the opposite driver.
    drivers=[(scale(ONE,-1),Q(1))];a=(Q(3,4),Q(1,4));b=conj(a)
    assert all(q[0]=='zero' for q in local_pair(drivers,a,b,refl))
    den=power(add(ONE,scale(a,-1)),2)
    chart=scale(mul(a,conj(den)),1/norm(den))
    assert chart[1]>chart[0]>0 # limiting direction outside initial visible sector
    print('PASS exact local pair equality/refusal and local-not-global counterexample',chart,flush=True)
if __name__=='__main__':main()
