"""Exact exterior-form checks of observer and circle-fibre Cartan consumers.
Selected local geometries and Hopf-type patch model; not physical acceptance.
"""
from itertools import combinations
import sympy as s

x = s.symbols('t x y z w', real=True)

def clean(f):
    return {k: v for k,a in f.items() if (v:=s.simplify(a)) != 0}

def add(*forms):
    out={}
    for f in forms:
        for k,v in f.items(): out[k]=out.get(k,0)+v
    return clean(out)

def mul(a,f): return clean({k:a*v for k,v in f.items()})

def wedge(f,g):
    out={}
    for i,a in f.items():
        for j,b in g.items():
            if set(i)&set(j): continue
            k=tuple(sorted(i+j)); sign=(-1)**sum(p>q for p in i for q in j)
            out[k]=out.get(k,0)+sign*a*b
    return clean(out)

def d(f):
    return add(*(wedge({(i,):s.diff(a,v)},{k:1}) for k,a in f.items() for i,v in enumerate(x)))

def contract(u,fs): return add(*(mul(v,f) for v,f in zip(u,fs)))

def tests():
    t,X,y,z,w=x; dt,dx,dy,dz,dw=({(i,):s.S.One} for i in range(5))
    e=[dt,dx,dy,add(dz,mul(X,dy))]
    # Metric-compatible connection with nonzero curvature.
    om=[[{} for j in range(4)] for i in range(4)]
    om[1][2]=mul(t,dz); om[2][1]=mul(-t,dz)
    T=[add(d(e[a]),*(wedge(om[a][b],e[b]) for b in range(4))) for a in range(4)]
    R=[[add(d(om[a][b]),*(wedge(om[a][c],om[c][b]) for c in range(4))) for b in range(4)] for a in range(4)]
    u=[-s.cosh(t),0,0,s.sinh(t)]; v=[s.cosh(t),0,0,s.sinh(t)]
    Du=[add(d({():u[a]}),*(mul(-u[b],om[b][a]) for b in range(4))) for a in range(4)]
    A=contract(u,e); P=contract(u,T); Q=add(*(wedge(Du[a],e[a]) for a in range(4)))
    F=d(A)
    assert F==add(P,Q) and d(F)=={}
    assert d(P)!={} and add(d(P),d(Q))=={}
    assert s.simplify(sum(a*b for a,b in zip(u,v)))==-1
    # Normalized dual j with u(j)=1, not metric positive orthogonality.
    j=[-a for a in v]; residual=[add(T[a],mul(-j[a],P)) for a in range(4)]
    assert contract(u,residual)=={}
    assert all(add(mul(j[a],P),residual[a])==T[a] for a in range(4))
    assert any(residual)
    # First Bianchi and transport closure on each fibre, with nonzero R.
    for a in range(4):
        DT=add(d(T[a]),*(wedge(om[a][b],T[b]) for b in range(4)))
        assert DT==add(*(wedge(R[a][b],e[b]) for b in range(4)))
    assert any(f for row in R for f in row)
    assert d(P)==add(*(wedge(Du[a],T[a]) for a in range(4)),*(mul(u[a],wedge(R[a][b],e[b])) for a in range(4) for b in range(4)))
    # Same projected torsion, differing corrected electromagnetic consumer:
    # zero spin connection, fixed coframe, variable observer, T=0.
    flat=[dt,dx,dy,dz]
    assert contract(u,[d(a) for a in flat])=={}
    assert d(contract(u,flat))!={} and d(contract([-1,0,0,0],flat))=={}
    # KK circle connection: arbitrary x-dependent radius and gauge patch.
    k=s.symbols('k',nonzero=True,real=True); b=s.exp(X)
    a=add(mul(t,dy),mul(X,dz)); f=d(a)
    theta=add(dw,mul(k,a)); chi=t*X
    shifted=add(dw,mul(-k,d({():chi})),mul(k,add(a,d({():chi}))))
    assert shifted==theta and d(theta)==mul(k,f) and d(f)=={}
    E5=mul(b,theta); T5=d(E5)
    assert T5==add(wedge(d({():b}),theta),mul(b*k,f))
    # Restrict to horizontal lifts: replace dw by -k A on each slot.
    def horizontal(form):
        return add(*(mul(c,fold([mul(-k,a) if i==4 else {(i,):1} for i in inds])) for inds,c in form.items()))
    assert horizontal(theta)=={} and horizontal(T5)==mul(b*k,f)
    assert T5!=mul(b*k,f)
    assert all(d(q)=={} for q in flat) and horizontal(T5)!={}
    # Horizontal bracket coefficients in the vertical direction.
    av=[a.get((i,),0) for i in range(4)]
    for i,jj in combinations(range(4),2):
        assert s.simplify(-k*(s.diff(av[jj],x[i])-s.diff(av[i],x[jj]))+k*f.get((i,jj),0))==0
    # Hopf-type patches: global curvature, integral winding, non-exact base F.
    th,ph=s.symbols('theta phi',real=True); n=s.symbols('n',integer=True)
    an=n*(1-s.cos(th))/(2*k); ass=-n*(1+s.cos(th))/(2*k)
    assert s.simplify(an-ass-n/k)==0
    assert s.simplify(s.diff(an,th)-s.diff(ass,th))==0
    assert s.integrate(s.integrate(k*s.diff(an,th),(th,0,s.pi)),(ph,0,2*s.pi))==2*s.pi*n
    assert s.simplify(s.exp(2*s.pi*s.I*n))==1
    # Routh reduction retains the scalar-radius force as well as Lorentz force.
    q,ydot,a_v,g_v,B=s.symbols('q ydot a_v g_v B',real=True,nonzero=True)
    L=(g_v+B**2*(ydot+k*a_v)**2)/2
    ysol=q/B**2-k*a_v
    assert s.simplify(s.diff(L,ydot).subs(ydot,ysol)-q)==0
    assert s.simplify((L-q*ydot).subs(ydot,ysol)-(g_v/2+k*q*a_v-q**2/(2*B**2)))==0
    # Existing KK Jordan action: radius variation cannot be discarded.
    R4,F2=s.symbols('R4 F2',real=True)
    density=B*R4-k**2*B**3*F2/4
    assert s.diff(density,B)==R4-3*k**2*B**2*F2/4
    print('PASS: projection/reconstruction, first Bianchi, nonfactorability, circle gauge, horizontal bracket, integral flux, Routh and radion checks')

def fold(forms):
    out={():s.S.One}
    for f in forms: out=wedge(out,f)
    return out

if __name__=='__main__': tests()
