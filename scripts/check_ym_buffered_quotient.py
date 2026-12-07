"""P.74 finite regression: resolvent, integrated collar, conditional redraw.
Not a continuous Wilson integration or physical-gap computation.
"""
from fractions import Fraction as F
from itertools import product


def run():
    checks = 0
    def check(b):
        nonlocal checks
        assert b
        checks += 1
    # Exact normal-direction Green function with r in (0,1).
    for r in (F(1, 11), F(1, 3), F(1, 2), F(3, 4), F(9, 10)):
        A = (1-r)**2/r
        s = 1/r-r
        def c(d): return r**abs(d)/s
        for d in range(-24, 25):
            check((A+2)*c(d)-c(d-1)-c(d+1) == int(d == 0))
            check(c(d)>0)
        for L in (4, 6, 12, 20):
            def cp(d):
                t = d % L
                return (r**t+r**(L-t))/(s*(1-r**L))
            for d in range(L):
                check((A+2)*cp(d)-cp(d-1)-cp(d+1)==int(d==0))
                check(cp(d)>=c(d))
    # Positive internal fragment and exterior reference.  u: core, c: collar.
    bits=(-1,1)
    uc=list(product(bits, repeat=2)); full=list(product(bits,repeat=3))
    for lam in (1,2,4):
        w={(u,c): F(lam+2+u*c,1) for u,c in uc}
        v={y:F(3+y,1) for y in bits}
        W={(u,c,y):F(8+2*u*c+2*c*y+u*y,1) for u,c,y in full}
        nu0={u:sum(w[u,c] for c in bits) for u in bits}
        WC={(u,y):sum(w[u,c]*W[u,c,y] for c in bits)/nu0[u] for u,y in uc}
        Z=sum(w[u,c]*v[y]*W[u,c,y] for u,c,y in full)
        p={(u,c,y):w[u,c]*v[y]*W[u,c,y]/Z for u,c,y in full}
        pc={(u,y):sum(p[u,c,y] for c in bits) for u,y in uc}
        py={y:sum(pc[u,y] for u in bits) for y in bits}
        for u,y in uc:
            check(pc[u,y]==nu0[u]*v[y]*WC[u,y]/Z)
        pairs=list(product(full, repeat=2)); coarsepairs=list(product(uc, repeat=2))
        def T(z):
            a,b=z
            return ((b[0],b[1],a[2]),(a[0],a[1],b[2]))
        def Tc(z):
            a,b=z
            return ((b[0],a[1]),(a[0],b[1]))
        def coarse(z): return tuple((u,y) for u,c,y in z)
        def prob(z): return p[z[0]]*p[z[1]]
        def probc(z): return pc[z[0]]*pc[z[1]]
        for z in pairs:
            check(coarse(T(z))==Tc(coarse(z)))
        ov=sum(min(prob(z),prob(T(z))) for z in pairs)
        ovc=sum(min(probc(z),probc(Tc(z))) for z in coarsepairs)
        check(ovc>=ov)
        # Conditional redraw after swapping only retained cores.
        def proposal(a,b):
            if coarse(b)!=Tc(coarse(a)): return F(0)
            return prob(b)/probc(coarse(b))
        for a in pairs:
            check(sum(proposal(a,b) for b in pairs)==1)
            for b in pairs:
                if not proposal(a,b): continue
                ar=probc(coarse(b))/probc(coarse(a))
                check(prob(b)*proposal(b,a)==ar*prob(a)*proposal(a,b))
                check(prob(a)*proposal(a,b)*min(1,ar)==prob(b)*proposal(b,a)*min(1,1/ar))
        # Total variance splitting for arbitrary signed mark polynomials.
        for coeff in product((-1,0,1),repeat=5):
            def f(t):
                u,c,y=t
                return F(coeff[0]*u+coeff[1]*c+coeff[2]*y+coeff[3]*u*y+coeff[4]*c*y)
            m={(u,y):sum(p[u,c,y]*f((u,c,y)) for c in bits)/pc[u,y] for u,y in uc}
            e={y:sum(pc[u,y]*m[u,y] for u in bits)/py[y] for y in bits}
            var=sum(p[t]*(f(t)-e[t[2]])**2 for t in full)
            removed=sum(p[t]*(f(t)-m[t[0],t[2]])**2 for t in full)
            rem=sum(pc[u,y]*(m[u,y]-e[y])**2 for u,y in uc)
            check(var==removed+rem)
            D=sum(probc(z)**2*probc(Tc(z))/(probc(z)+probc(Tc(z)))**2*(m[z[0]]-m[Tc(z)[0]])**2 for z in coarsepairs)
            check(D<=rem)
            check(removed+D<=var)
    # Exponent arithmetic for d^16 R^-2; no physical-scale extrapolation.
    for j in range(1,10):
        R=2**(16*j)
        d=2**j
        check(F(d**16,R**2)==F(1,2**(16*j)))
        check(F((2**(2*j))**16,R**2)==1)
    print(f'{checks} exact rational/integer controls PASS')

if __name__=='__main__': run()
